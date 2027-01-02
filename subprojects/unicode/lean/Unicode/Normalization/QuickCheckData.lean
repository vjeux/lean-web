import Unicode.Normalization.Data
import Unicode.Normalization.QuickCheck

/-!
# The quick checks of the versions are right

`editions_are_quick`: the values that the files have for the four properties are as the proofs of `Normalization/QuickCheck.lean`
ask. Each composite is looked at by itself; what is about all code points is said of sets of them, each a number with a bit for
every code point.
-/

namespace Unicode.Database

variable (db : Database)

/-! ## What is checked -/

/-- What a function gives for a number that is calculated first: the kernel would do it again wherever the number is. -/
def withNumber {α : Type} (n : Nat) (f : Nat → α) : α := match n with
  | 0 => f 0
  | n + 1 => f (n + 1)

/-- `count` numbers from `first` on, each as a bit. -/
def rangePoints (first count : Nat) : Nat := Nat.shiftLeft (Nat.sub (Nat.pow 2 count) 1) first

/-- The Hangul syllables, each as a bit. -/
def syllables : Nat := rangePoints 0xAC00 11172

/-- The composites of the table, each as a bit. -/
def compositePoints : (pairs : List (List Nat × Nat)) → Nat
  | [] => 0
  | (_, p) :: pairs => Nat.lor (compositePoints pairs) (Nat.shiftLeft 1 p)

/-- Whether each number of one set is in the other one. -/
def isWithin (a b : Nat) : Bool := Nat.beq (Nat.lor a b) b

/-- What the classes have for a form. -/
def tableOf (form : Form) : Table := match form with
  | .nfd => Gen.nfdQuickCheckOfClass
  | .nfkd => Gen.nfkdQuickCheckOfClass
  | .nfc => Gen.nfcQuickCheckOfClass
  | .nfkc => Gen.nfkcQuickCheckOfClass

def forms : List Form := [.nfd, .nfkd, .nfc, .nfkc]

/-- The code points of a set of classes: those with one value for a form, each as a bit. -/
def pointsOf (form : Form) (value : QuickCheck) : Nat := db.classesTable.within ((tableOf form).bits fun v => QuickCheck.ofNat v =
    value)

/-- The starters, each as a bit. -/
def starterPoints : Nat := db.classesTable.within (Gen.canonicalCombiningClassOfClass.bits fun n => Nat.beq n 0)

/-- The code points whose type of decomposition is applied in a form, each as a bit. -/
def mappedPoints (form : Form) : Nat :=
  db.classesTable.within (Gen.decompositionTypeOfClass.bits fun v => (DecompositionType.ofNat v).isApplied form.isCompatible)

/-- What is checked of the sets: a character with `No` has a mapping in that form; and one that has a mapping without `No` is a
composite or a syllable, which only the forms that compose have. -/
def setsAreQuick : Bool :=
  db.classesTable.isShaped && db.decompositionMappingTable.isShaped &&
    withNumber db.decompositionMappingTable.used fun used => withNumber (compositePoints db.composites.toList) fun composites =>
      forms.all fun form => withNumber (db.pointsOf form .No) fun no => withNumber (db.mappedPoints form) fun mapped =>
        isWithin no (Nat.lor (Nat.land mapped used) syllables) && match form.isComposed with
          | true => isWithin (Nat.land mapped used) (Nat.lor no composites)
          | false => isWithin (Nat.lor (Nat.land mapped used) syllables) no

/-- What is checked of a composite `p` of `l` and `d`. -/
def isQuickComposite (l d p : Nat) : Bool :=
  (Hangul.compose? l d).isNone && db.isStarter l && db.isStarter p && [Form.nfc, .nfkc].all fun form =>
    db.quickCheckOf form d = .Maybe && match db.quickCheckOf form p with
      | .No => db.quickCheckOf form l = .No
      | .Maybe => true
      | .Yes => db.quickCheckOf form l = .Yes && (db.mapping? form.isCompatible d).isNone &&
          (db.decompose form.isCompatible l).tail.all fun e => !db.isReorderable e d

def compositesAreQuick : Bool := db.composites.toList.all fun (s, p) => match s with
  | [l, d] => db.isQuickComposite l d p
  | _ => false

/-- What is checked of Hangul: syllables and the leading consonants that they have are starters with `Yes`, and the vowels and
trailing consonants are starters with `Maybe`. That these have no mapping, `jamo_are_alone` says. -/
def hangulIsQuick : Bool :=
  isWithin (Nat.lor syllables (rangePoints 0x1100 19)) db.starterPoints &&
    isWithin (Nat.lor (rangePoints 0x1161 21) (rangePoints 0x11A8 27)) db.starterPoints && [Form.nfc, .nfkc].all fun form =>
    isWithin (Nat.lor syllables (rangePoints 0x1100 19)) (db.pointsOf form .Yes) &&
      isWithin (Nat.lor (rangePoints 0x1161 21) (rangePoints 0x11A8 27)) (db.pointsOf form .Maybe)

theorem hangul_is_quick : ∀ db ∈ editions, db.hangulIsQuick = true := of_editions (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
theorem sets_are_quick : ∀ db ∈ editions, db.setsAreQuick = true := of_editions (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
/-- spec 061 FR20: the second part of each composite has Maybe; where the composite has No its first part has it too, and where it has Yes the first part has Yes, the second part has no mapping, and it stays behind all that the first one is decomposed to. So a quick check misses nothing that is composed. [UAX #15: 9.2/requirement-2/2; explains: 9.2/requirement-2/1, 3, 4] -/
theorem composites_are_quick : ∀ db ∈ editions, db.compositesAreQuick = true :=
  of_editions (by decide +kernel) (by decide +kernel)

theorem classes_are_shaped : (∀ form, (tableOf form).isShaped = true ∧ (tableOf form).half = 4096) ∧
    Gen.decompositionTypeOfClass.isShaped = true ∧ Gen.decompositionTypeOfClass.half = 4096 := by
  refine ⟨fun form => ?_, by decide +kernel⟩
  cases form <;> decide +kernel

/-! ## What follows for each code point -/

variable {db}

theorem withNumber_eq {α : Type} (n : Nat) (f : Nat → α) : withNumber n f = f n := by cases n <;> rfl

theorem of_isWithin {a b : Nat} (h : isWithin a b = true) {i : Nat} (ha : a.testBit i = true) : b.testBit i = true := by
  have h : a ||| b = b := Nat.eq_of_beq_eq_true h
  rw [← h, Nat.testBit_or, ha, Bool.true_or]

theorem testBit_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..

theorem testBit_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..

theorem testBit_from (first count c : Nat) : (rangePoints first count).testBit c =
    (decide (first ≤ c) && decide (c - first < count)) := by
  show ((2 ^ count - 1) <<< first).testBit c = _
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]

theorem testBit_syllables (c : Nat) : syllables.testBit c = (Hangul.mapping? c).isSome := by
  rw [syllables, testBit_from, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_iff, Option.isSome_iff_exists, Hangul.mapping?_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h0 : (c - 0xAC00) % 28 = 0
    · exact ⟨_, c - 0xAC00, by omega, h2, .inl ⟨h0, rfl⟩⟩
    · exact ⟨_, c - 0xAC00, by omega, h2, .inr ⟨h0, rfl⟩⟩
  · rintro ⟨_, i, rfl, hi, _⟩; omega

theorem testBit_compositePoints {pairs : List (List Nat × Nat)} {c : Nat} (h : (compositePoints pairs).testBit c = true) :
    ∃ s, (s, c) ∈ pairs := by
  induction pairs with
  | nil => simp [compositePoints] at h
  | cons pair pairs ih =>
    obtain ⟨s, p⟩ := pair
    rw [compositePoints, testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨s', hs⟩ := ih h; exact ⟨s', by simp [hs]⟩
    · have h : (1 <<< p).testBit c = true := h
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨s, by rw [show c = p by omega]; simp⟩

/-- The set of the code points whose class has a property. -/
theorem testBit_points {t : Table} (hc : db.classesTable.isShaped = true) (hh : db.classesTable.half = 0x100000)
    (hs : db.classesTable.size = 8192) (ht : t.isShaped = true ∧ t.half = 4096) (p : Nat → Bool) (c : Nat) :
    (db.classesTable.within (t.bits p)).testBit c = (decide (c < 0x200000) && p (t.get (db.classOf c))) := by
  have hk : db.classesTable.get c < 8192 := hs ▸ Table.get_lt hc c
  have hk' : db.classOf c = db.classesTable.get c := Nat.mod_eq_of_lt hk
  rw [Table.testBit_within hc, Table.testBit_bits ht.1, ht.2, hh, hk']
  simp [show db.classesTable.get c < 2 * 4096 from hk]

theorem quickCheckOf_eq (form : Form) (c : Nat) : db.quickCheckOf form c = .ofNat ((tableOf form).get (db.classOf c)) := by
  cases form <;> rfl

theorem mapping?_isSome (form : Form) (c : Nat) : (db.mapping? form.isCompatible c).isSome =
    ((Hangul.mapping? c).isSome || (!Nat.beq (db.decompositionMappingTable.get c) 0 &&
      (db.decompositionType c).isApplied form.isCompatible)) := by
  unfold mapping?
  cases Hangul.mapping? c with
  | some _ => rfl
  | none =>
    cases h : Nat.beq (db.decompositionMappingTable.get c) 0 with
    | true => rw [sequence_eq_none (Nat.eq_of_beq_eq_true h)]; rfl
    | false =>
      rw [sequence_eq fun h0 => by rw [h0] at h; cases h]
      cases (db.decompositionType c).isApplied form.isCompatible <;> rfl

theorem shapes_of_editions : ∀ db ∈ editions, db.classesTable.half = 0x100000 ∧ db.classesTable.size = 8192 ∧
    db.decompositionMappingTable.half = 0x100000 := by decide +kernel

/-- What `setsAreQuick` says of one code point and one form. -/
theorem of_setsAreQuick {db : Database} (hdb : db ∈ editions) (form : Form) {c : Nat} (hc : c < 0x200000) :
    (db.quickCheckOf form c = .No → (db.mapping? form.isCompatible c).isSome) ∧
      ((db.mapping? form.isCompatible c).isSome → db.quickCheckOf form c = .No ∨
        (form.isComposed = true ∧ ((Hangul.mapping? c).isSome ∨ ∃ s, (s, c) ∈ db.composites.toList))) := by
  have h := sets_are_quick db hdb
  simp only [setsAreQuick, withNumber_eq, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hs, hm⟩, h⟩ := h
  obtain ⟨hh, hz, _⟩ := shapes_of_editions db hdb
  obtain ⟨ht, hd⟩ := classes_are_shaped
  obtain ⟨h1, h2⟩ := h form (by cases form <;> simp [forms])
  have no : (db.pointsOf form .No).testBit c = decide (db.quickCheckOf form c = .No) := by
    rw [pointsOf, testBit_points hs hh hz (ht form), quickCheckOf_eq]; simp [hc]
  have mapped : (db.mappedPoints form).testBit c = (db.decompositionType c).isApplied form.isCompatible := by
    rw [mappedPoints, testBit_points hs hh hz hd]
    simp only [hc, decide_true, Bool.true_and]; rfl
  have used : db.decompositionMappingTable.used.testBit c = !Nat.beq (db.decompositionMappingTable.get c) 0 :=
      Table.testBit_used hm c
  rw [mapping?_isSome]
  constructor
  · intro hn
    have := of_isWithin h1 (i := c) (by rw [no]; simpa using hn)
    rw [testBit_lor, testBit_land, mapped, used, testBit_syllables] at this
    rwa [Bool.or_comm, Bool.and_comm] at this
  · intro hs'
    cases hf : form.isComposed with
    | true =>
      rw [hf] at h2
      cases hy : (Hangul.mapping? c).isSome with
      | true => exact .inr ⟨rfl, .inl rfl⟩
      | false =>
        have := of_isWithin h2 (i := c) (by rw [testBit_land, mapped, used, Bool.and_comm]; simpa [hy] using hs')
        rw [testBit_lor, no, Bool.or_eq_true, decide_eq_true_iff] at this
        exact this.imp id fun h => ⟨rfl, .inr (testBit_compositePoints h)⟩
    | false =>
      rw [hf] at h2
      have := of_isWithin h2 (i := c)
        (by rw [testBit_lor, testBit_land, mapped, used, testBit_syllables, Bool.or_comm, Bool.and_comm]; exact hs')
      rw [no, decide_eq_true_iff] at this
      exact .inl this

/-- A pair that is composed: Hangul's by arithmetic, or one of the table. -/
theorem composite?_cases {db : Database} (hdb : db ∈ editions) {l d p : Nat} (h : db.composite? l d = some p) :
    Hangul.mapping? p = some [l, d] ∨ (Hangul.mapping? p = none ∧ ([l, d], p) ∈ db.composites.toList) := by
  have hm := (editions_are_normalizing hdb).ofComposite h
  unfold composite? at h
  split at h
  · next s hs => cases h; exact .inl (Hangul.compose_iff.1 hs)
  · split at h
    · cases h
    · next hne =>
      cases h
      have ho := composites_are_right db hdb
      rw [compositesAreRight, Bool.and_eq_true] at ho
      cases hh : Hangul.mapping? (db.composites.find [l, d]) with
      | some text => rw [mapping?, hh] at hm; exact .inl hm
      | none => exact .inr ⟨rfl, (Strings.find_iff ho.1 [l, d] hne).1 rfl⟩

/-- What `hangulIsQuick` says of the two parts of a syllable and of the syllable. -/
theorem of_hangul {db : Database} (hdb : db ∈ editions) {l d p : Nat} (h : Hangul.mapping? p = some [l, d]) :
    (∀ c ∈ [l, p], db.isStarter c = true ∧ db.quickCheckOf .nfc c = .Yes ∧ db.quickCheckOf .nfkc c = .Yes) ∧
      db.isStarter d = true ∧ db.quickCheckOf .nfc d = .Maybe ∧ db.quickCheckOf .nfkc d = .Maybe := by
  have hq := hangul_is_quick db hdb
  simp only [hangulIsQuick, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hq
  obtain ⟨⟨hs, hs'⟩, ⟨h1, h2⟩, h3, h4⟩ := hq
  have hshape := sets_are_quick db hdb
  simp only [setsAreQuick, Bool.and_eq_true] at hshape
  obtain ⟨hh, hz, _⟩ := shapes_of_editions db hdb
  have value {form : Form} {v : QuickCheck} {c : Nat} (h : (db.pointsOf form v).testBit c = true) :
      db.quickCheckOf form c = v := by
    rw [pointsOf, testBit_points hshape.1.1 hh hz (classes_are_shaped.1 form), Bool.and_eq_true, decide_eq_true_iff,
      decide_eq_true_iff] at h
    rw [quickCheckOf_eq, h.2]
  have starter {c : Nat} (h : db.starterPoints.testBit c = true) : db.isStarter c = true := by
    rw [starterPoints, testBit_points hshape.1.1 hh hz ⟨marks_are_canonical.1, marks_are_canonical.2.2.1⟩, Bool.and_eq_true] at h
    exact h.2
  -- Which numbers the parts of a syllable are.
  have hp : (Nat.lor syllables (rangePoints 0x1100 19)).testBit p = true := by rw [testBit_lor, testBit_syllables, h]; rfl
  have hl : (Nat.lor syllables (rangePoints 0x1100 19)).testBit l = true := by
    rw [testBit_lor, Bool.or_eq_true, testBit_from]
    obtain ⟨i, _, hi, ⟨h0, he⟩ | ⟨h0, he⟩⟩ := Hangul.mapping?_iff.1 h
    · obtain ⟨rfl, _⟩ := List.cons_eq_cons.1 he
      exact .inr (by simp; omega)
    · obtain ⟨rfl, _⟩ := List.cons_eq_cons.1 he
      refine .inl ?_
      rw [testBit_syllables, Hangul.mapping?_iff.2 ⟨i / 28 * 28, rfl, by omega, .inl ⟨by omega, rfl⟩⟩]; rfl
  have hd : (Nat.lor (rangePoints 0x1161 21) (rangePoints 0x11A8 27)).testBit d = true := by
    rw [testBit_lor, testBit_from, testBit_from]
    obtain ⟨i, _, hi, ⟨h0, he⟩ | ⟨h0, he⟩⟩ := Hangul.mapping?_iff.1 h <;> obtain ⟨_, he⟩ := List.cons_eq_cons.1 he <;>
      obtain ⟨rfl, _⟩ := List.cons_eq_cons.1 he <;> simp <;> omega
  refine ⟨fun c hc => ?_, starter (of_isWithin hs' hd), value (of_isWithin h2 hd), value (of_isWithin h4 hd)⟩
  rcases of_mem_pair hc with rfl | rfl
  · exact ⟨starter (of_isWithin hs hl), value (of_isWithin h1 hl), value (of_isWithin h3 hl)⟩
  · exact ⟨starter (of_isWithin hs hp), value (of_isWithin h1 hp), value (of_isWithin h3 hp)⟩

/-- The second part of a syllable has no mapping. -/
theorem mapping?_of_hangul {db : Database} (hdb : db ∈ editions) {l d p : Nat} (h : Hangul.mapping? p = some [l, d])
    (isCompatible : Bool) : db.mapping? isCompatible d = none := by
  have hj := jamo_are_alone db hdb
  simp only [jamoAreAlone, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hj
  obtain ⟨i, _, hi, ⟨h0, he⟩ | ⟨h0, he⟩⟩ := Hangul.mapping?_iff.1 h <;> obtain ⟨_, he⟩ := List.cons_eq_cons.1 he <;>
    obtain ⟨rfl, _⟩ := List.cons_eq_cons.1 he
  · exact mapping?_of_isAlone (hj.1.2 _ (by omega)) _
  · exact mapping?_of_isAlone (hj.2 _ (by omega)) _

theorem of_table {db : Database} (hdb : db ∈ editions) {l d p : Nat} (h : ([l, d], p) ∈ db.composites.toList) :
    db.isQuickComposite l d p = true := by
  have := List.all_eq_true.1 (composites_are_quick db hdb) _ h
  exact this

theorem not_composed {form : Form} (h : form.isComposed = true) : form = .nfc ∨ form = .nfkc :=
    by cases form <;> simp_all [Form.isComposed]

theorem lt_of_mapping {db : Database} (hdb : db ∈ editions) {form : Form} {c : Nat}
    (h : (db.mapping? form.isCompatible c).isSome) : c < 0x200000 := by
  rw [mapping?_isSome, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨i, rfl, hi, _⟩ := Hangul.mapping?_iff.1 h; omega
  · rw [Bool.and_eq_true] at h
    refine Decidable.byContradiction fun hc => ?_
    have hb : Nat.blt c (Nat.add db.decompositionMappingTable.half db.decompositionMappingTable.half) = false := by
      rw [(shapes_of_editions db hdb).2.2, Bool.eq_false_iff]; intro hb; have : c < 0x100000 + 0x100000 := Nat.blt_eq.mp hb; omega
    have : db.decompositionMappingTable.get c = 0 := by rw [Table.get, hb]
    rw [this] at h; simp at h

/-- The data of the quick checks are as the proofs ask, in every version that is here. -/
theorem editions_are_quick {db : Database} (hdb : db ∈ editions) : db.IsQuick := by
  have parts {l d p : Nat} (h : db.composite? l d = some p) : (Hangul.mapping? p = some [l, d]) ∨ db.isQuickComposite l d p =
      true :=
    (composite?_cases hdb h).imp id fun h => of_table hdb h.2
  have spec {l d p : Nat} (h : db.isQuickComposite l d p = true) : db.isStarter l = true ∧ db.isStarter p = true ∧
      Hangul.compose? l d = none ∧
      ∀ form ∈ [Form.nfc, .nfkc], db.quickCheckOf form d = .Maybe ∧ (db.quickCheckOf form p = .No → db.quickCheckOf form l =
          .No) ∧
        (db.quickCheckOf form p = .Yes → db.quickCheckOf form l = .Yes ∧ db.mapping? form.isCompatible d = none ∧
          ∀ e ∈ (db.decompose form.isCompatible l).tail, db.isReorderable e d = false) := by
    simp only [isQuickComposite, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1.1.2, h.1.2, Option.isNone_iff_eq_none.1 h.1.1.1, fun form hf => ⟨(h.2 form hf).1, fun hn => ?_, fun hy => ?_⟩⟩
    · have := (h.2 form hf).2; rw [hn] at this; simpa using this
    · have := (h.2 form hf).2; rw [hy] at this
      simpa [Bool.and_eq_true, List.all_eq_true, and_assoc] using this
  refine ⟨editions_are_normalizing hdb, fun {form c} hn => ?_, fun {form l d p} hf hp hn => ?_, fun {form c text} hm hy => ?_,
    fun {form l d p} hf hp => ?_, fun {l d p} hp => ?_⟩
  · -- A code point with `No` is below 200000, where the set says that it has a mapping.
    refine Option.isSome_iff_ne_none.1 ((of_setsAreQuick hdb form ?_).1 hn)
    refine Decidable.byContradiction fun hc => ?_
    have hb : Nat.blt c (Nat.add db.classesTable.half db.classesTable.half) = false := by
      rw [(shapes_of_editions db hdb).1, Bool.eq_false_iff]; intro hb; have : c < 0x100000 + 0x100000 := Nat.blt_eq.mp hb; omega
    have h0 : db.classOf c = 0 := by rw [classOf, Table.get, hb]; rfl
    rw [quickCheckOf_eq, h0] at hn
    revert hn; cases form <;> decide +kernel
  · rcases parts hp with h | h
    · have := (of_hangul hdb h).1 p (by simp)
      rcases not_composed hf with rfl | rfl
      · rw [this.2.1] at hn; cases hn
      · rw [this.2.2] at hn; cases hn
    · exact ((spec h).2.2.2 form (by simpa using not_composed hf)).2.1 hn
  · have hs : (db.mapping? form.isCompatible c).isSome := by rw [hm]; rfl
    rcases (of_setsAreQuick hdb form (lt_of_mapping hdb hs)).2 hs with hn | ⟨hf, h⟩
    · rw [hn] at hy; cases hy
    · refine ⟨hf, ?_⟩
      -- A syllable, or a composite of the table, whose mapping is the canonical one in both forms.
      have two {l d : Nat} (h : db.mapping? false c = some [l, d]) : text = [l, d] := by
        cases hk : form.isCompatible with
        | false => rw [hk, h] at hm; exact (Option.some.inj hm).symm
        | true => rw [hk, mapping?_true h] at hm; exact (Option.some.inj hm).symm
      cases hh : Hangul.mapping? c with
      | some t =>
        obtain ⟨l, d, rfl⟩ : ∃ l d, t = [l, d] := by
          obtain ⟨i, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ := Hangul.mapping?_iff.1 hh <;> exact ⟨_, _, h⟩
        have hc : db.composite? l d = some c := by rw [composite?, Hangul.compose_iff.2 hh]
        obtain ⟨h1, hd, _⟩ := of_hangul hdb hh
        have hl := h1 l (by simp)
        have hly : db.quickCheckOf form l = .Yes := by rcases not_composed hf with rfl | rfl <;> simp [hl]
        exact ⟨l, d, two (by rw [mapping?, hh]), hc, hly, mapping?_of_hangul hdb hh _, fun e _ => isReorderable_before hd e⟩
      | none =>
        rw [hh] at h
        obtain ⟨s, hs⟩ := h.resolve_left (by simp)
        have hk := composites_are_quick db hdb
        obtain ⟨l, d, rfl⟩ : ∃ l d, s = [l, d] := by
          have := List.all_eq_true.1 hk _ hs
          match s, this with
          | [l, d], _ => exact ⟨l, d, rfl⟩
        have hr := composites_are_right db hdb
        rw [compositesAreRight, Bool.and_eq_true] at hr
        have hcm : db.mapping? false c = some [l, d] := by simpa using List.all_eq_true.1 hr.2 _ hs
        obtain ⟨_, _, _, _, _, hne⟩ := Strings.bounds hr.1 hs
        obtain ⟨_, _, hn, hq⟩ := spec (of_table hdb hs)
        refine ⟨l, d, two hcm, ?_, (hq form (by simpa using not_composed hf)).2.2 hy⟩
        rw [composite?, hn, (Strings.find_iff hr.1 [l, d] hne).2 hs]
        cases c with
        | zero => exact absurd rfl hne
        | succ c => rfl
  · rcases parts hp with h | h
    · have := (of_hangul hdb h).2.2
      rcases not_composed hf with rfl | rfl
      · exact this.1
      · exact this.2
    · exact ((spec h).2.2.2 form (by simpa using not_composed hf)).1
  · rcases parts hp with h | h
    · have := (of_hangul hdb h).1
      exact ⟨(this l (by simp)).1, (this p (by simp)).1⟩
    · exact ⟨(spec h).1, (spec h).2.1⟩

/-! ## The answers, for the versions -/

/-- spec 061 FR2, FR20: a text whose quick check gives `Yes` is in the form (UAX #15 §9). [UAX #15: 4/requirement-7/2; 9/requirement-1/3] -/
theorem isNormalized_of_quickCheck_yes {db : Database} (h : db ∈ editions) {form : Form} {text : List Nat}
    (hy : db.quickCheck form text = .Yes) : db.isNormalized form text = true := by
  rw [isNormalized, beq_iff_eq]; exact (editions_are_quick h).normalize_of_quickCheck_yes hy

/-- spec 061 FR2, FR20: after `No`, it is not. [UAX #15: 4/requirement-7/2; 9/requirement-1/3] -/
theorem isNormalized_of_quickCheck_no {db : Database} (h : db ∈ editions) {form : Form} {text : List Nat}
    (hn : db.quickCheck form text = .No) : db.isNormalized form text = false := by
  rw [isNormalized, beq_eq_false_iff_ne]; exact (editions_are_quick h).normalize_of_quickCheck_no hn

end Unicode.Database
