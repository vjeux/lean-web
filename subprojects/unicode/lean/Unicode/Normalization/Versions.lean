import Unicode.Normalization.Pairs

/-!
# A text has the same forms in a later version (UAX #15 §3, §11)

The annex asks of every version after 4.1 that it gives a text the forms that the versions before it gave, when these have all of its characters (§3/requirement-1, §3/prose-5, §11/prose-3, §11/prose-5, §11.1/prose-2, §11.1/prose-3).
`normalize_later` says it of the two versions that are here, for every text and form: what a browser with 17.0.0 gives is what the newest version gives.
-/

namespace Unicode.Database

/-- Whether a version has a code point as an assigned one. -/
def isAssigned (db : Database) (c : Nat) : Bool := db.generalCategory c != .Cn

/-- What the forms take from the data of a version, for the code points with a property: what `db'` has of them is what `db` has, and no others come of them. -/
structure Agrees (db db' : Database) (own : Nat → Prop) : Prop where
  mapping {k : Bool} {c : Nat} : own c → db'.mapping? k c = db.mapping? k c
  isClosed {k : Bool} {c : Nat} {text : List Nat} : own c → db.mapping? k c = some text → ∀ d ∈ text, own d
  combiningClass {c : Nat} : own c → db'.canonicalCombiningClass c = db.canonicalCombiningClass c
  composite {l c : Nat} : own l → own c → db'.composite? l c = db.composite? l c
  isComposed {l c p : Nat} : own l → own c → db.composite? l c = some p → own p

variable {db db' : Database} {own : Nat → Prop}

namespace Agrees

theorem decomposeWith (h : db.Agrees db' own) (k : Bool) : ∀ (depth : Nat) {c : Nat}, own c →
    db'.decomposeWith k depth c = db.decomposeWith k depth c ∧ ∀ d ∈ db.decomposeWith k depth c, own d
  | 0, c, hc => ⟨rfl, fun d hd => by rw [Database.decomposeWith, List.mem_singleton] at hd; exact hd ▸ hc⟩
  | depth + 1, c, hc => by
    rw [Database.decomposeWith, Database.decomposeWith, h.mapping hc]
    cases hm : db.mapping? k c with
    | none => exact ⟨rfl, fun d hd => by rw [List.mem_singleton] at hd; exact hd ▸ hc⟩
    | some text =>
      have ht := h.isClosed hc hm
      refine ⟨flatMap_congr fun d hd => (h.decomposeWith k depth (ht d hd)).1, fun d hd => ?_⟩
      obtain ⟨e, he, hd⟩ := List.mem_flatMap.1 hd
      exact (h.decomposeWith k depth (ht e he)).2 d hd

theorem insert (h : db.Agrees db' own) {a : Nat} (ha : own a) {rest : List Nat} (hr : ∀ c ∈ rest, own c) : db'.insert a rest = db.insert a rest := by
  induction rest with
  | nil => rfl
  | cons b rest ih =>
    have hb : db'.isReorderable a b = db.isReorderable a b := by rw [isReorderable, isReorderable, h.combiningClass ha, h.combiningClass (hr b (by simp))]
    rw [Database.insert, Database.insert, hb, ih fun c hc => hr c (List.mem_cons_of_mem b hc)]

theorem order (h : db.Agrees db' own) {text : List Nat} (ht : ∀ c ∈ text, own c) : db'.order text = db.order text := by
  induction text with
  | nil => rfl
  | cons a rest ih =>
    have hr := fun c hc => ht c (List.mem_cons_of_mem a hc)
    rw [Database.order, Database.order, ih hr, h.insert (ht a (by simp)) fun c hc => hr c ((db.mem_order).1 hc)]

theorem isStarter (h : db.Agrees db' own) {c : Nat} (hc : own c) : db'.isStarter c = db.isStarter c := by rw [Database.isStarter, Database.isStarter, h.combiningClass hc]

theorem isBlocked (h : db.Agrees db' own) {between : List Nat} (hb : ∀ b ∈ between, own b) {c : Nat} (hc : own c) : db'.isBlocked between c = db.isBlocked between c := by
  induction between with
  | nil => rfl
  | cons b between ih =>
    have := ih fun d hd => hb d (List.mem_cons_of_mem b hd)
    rw [Database.isBlocked, Database.isBlocked] at this ⊢
    rw [List.any_cons, List.any_cons, this, h.isStarter (hb b (by simp)), h.combiningClass hc, h.combiningClass (hb b (by simp))]

theorem composeAfter (h : db.Agrees db' own) {rest : List Nat} (hr : ∀ c ∈ rest, own c) {l : Nat} (hl : own l) {between : List Nat} (hb : ∀ b ∈ between, own b) :
    db'.composeAfter l between rest = db.composeAfter l between rest := by
  induction rest generalizing l between with
  | nil => rfl
  | cons c rest ih =>
    have hc := hr c (by simp)
    have hr := fun d hd => hr d (List.mem_cons_of_mem c hd)
    have hcb : ∀ b ∈ c :: between, own b := by simpa using ⟨hc, hb⟩
    rw [Database.composeAfter, Database.composeAfter, h.isBlocked hb hc, h.composite hl hc, h.isStarter hc, ih hr hc (between := []) (by simp), ih hr hl hcb]
    split
    · next p _ hp => exact ih hr (h.isComposed hl hc hp) hb
    · rfl

theorem compose (h : db.Agrees db' own) {text : List Nat} (ht : ∀ c ∈ text, own c) : db'.compose text = db.compose text := by
  induction text with
  | nil => rfl
  | cons c rest ih =>
    have hr := fun d hd => ht d (List.mem_cons_of_mem c hd)
    rw [Database.compose, Database.compose, h.isStarter (ht c (by simp)), h.composeAfter hr (ht c (by simp)) (by simp), ih hr]

theorem normalize (h : db.Agrees db' own) (form : Form) {text : List Nat} (ht : ∀ c ∈ text, own c) : db'.normalize form text = db.normalize form text := by
  have hd : ∀ c ∈ text.flatMap (db.decompose form.isCompatible), own c := fun c hc => by
    obtain ⟨d, hd, hc⟩ := List.mem_flatMap.1 hc
    exact (h.decomposeWith _ depths (ht d hd)).2 c hc
  have he : db'.decomposition form.isCompatible text = db.decomposition form.isCompatible text := by
    have hf : text.flatMap (db'.decompose form.isCompatible) = text.flatMap (db.decompose form.isCompatible) :=
      flatMap_congr fun c hc => (h.decomposeWith _ depths (ht c hc)).1
    rw [decomposition, decomposition, hf, h.order hd]
  rw [Database.normalize, Database.normalize, he]
  split
  · rfl
  · exact h.compose fun c hc => hd c ((db.mem_order).1 hc)

end Agrees

/-! ## The two versions -/

/-- The code points that a version has, each as a bit. -/
def assignedPoints (db : Database) : Nat := db.classesTable.within (Gen.generalCategoryOfClass.bits fun n => GeneralCategory.ofNat n != .Cn)

/-- The code points whose class has a bit in a table of the classes, each as a bit. -/
def bitPoints (db : Database) (t : Table) (i : Nat) : Nat := db.classesTable.within (t.bits (·.testBit i))

/-- What is checked of the classes of two versions: of the code points that the older one has, both have the same combining classes and types, and what is made of Hangul by rule are some of them. -/
def keepsClasses (old new : Database) : Bool :=
  old.classesTable.isShaped && new.classesTable.isShaped && withNumber old.assignedPoints fun own =>
    (List.range 8).all (fun i => Nat.beq (Nat.land (Nat.xor (old.bitPoints Gen.canonicalCombiningClassOfClass i) (new.bitPoints Gen.canonicalCombiningClassOfClass i)) own) 0) &&
      (List.range 5).all (fun i => Nat.beq (Nat.land (Nat.xor (old.bitPoints Gen.decompositionTypeOfClass i) (new.bitPoints Gen.decompositionTypeOfClass i)) own) 0) &&
      isWithin (Nat.lor syllables (Nat.lor (rangePoints 0x1100 19) (Nat.lor (rangePoints 0x1161 21) (rangePoints 0x11A8 27)))) own

/-- What is checked of each mapping of the older version: the newer one has the same one, and the older one has its characters. -/
def keepsMapping (old new : Database) (c n : Nat) : Bool := Nat.beq (new.decompositionMappingTable.get c) n && (textOf n).all old.isAssigned

/-- What is checked of each mapping of the newer version: the older one has the same one, or hasn't the code point. -/
def isKeptMapping (old : Database) (c n : Nat) : Bool := Nat.beq (old.decompositionMappingTable.get c) n || !old.isAssigned c

/-- What is checked of the pairs that compose: both versions have the same ones of the code points that the older one has. -/
def keepsComposites (old new : Database) : Bool :=
  old.composites.toList.all (fun (s, p) => Nat.beq (new.composites.find s) p && old.isAssigned p) &&
    new.composites.toList.all fun (s, p) => Nat.beq (old.composites.find s) p || s.any (!old.isAssigned ·)

theorem classes_are_kept : v17_0_0.keepsClasses v18_0_0 = true := by decide +kernel

-- The kernel takes the mappings in parts, for all of them at once would need more memory than a small machine has.
theorem first_mappings_are_kept : v17_0_0.decompositionMappingTable.checkWithin 0 0xF900 (v17_0_0.keepsMapping v18_0_0) = true := by decide +kernel
theorem last_mappings_are_kept : v17_0_0.decompositionMappingTable.checkFrom 0xF900 (v17_0_0.keepsMapping v18_0_0) = true := by decide +kernel

theorem mappings_are_kept : v17_0_0.decompositionMappingTable.check (v17_0_0.keepsMapping v18_0_0) = true := Table.check_of_parts first_mappings_are_kept last_mappings_are_kept

theorem first_mappings_are_no_others : v18_0_0.decompositionMappingTable.checkWithin 0 0xF900 v17_0_0.isKeptMapping = true := by decide +kernel
theorem last_mappings_are_no_others : v18_0_0.decompositionMappingTable.checkFrom 0xF900 v17_0_0.isKeptMapping = true := by decide +kernel

theorem mappings_are_no_others : v18_0_0.decompositionMappingTable.check v17_0_0.isKeptMapping = true := Table.check_of_parts first_mappings_are_no_others last_mappings_are_no_others

set_option maxRecDepth 8000 in
theorem composites_are_kept : v17_0_0.keepsComposites v18_0_0 = true := by decide +kernel

theorem tables_of_classes : Gen.canonicalCombiningClassOfClass.isShaped = true ∧ Gen.canonicalCombiningClassOfClass.half = 4096 ∧ Gen.canonicalCombiningClassOfClass.size = 256 ∧
    Gen.decompositionTypeOfClass.isShaped = true ∧ Gen.decompositionTypeOfClass.half = 4096 ∧ Gen.decompositionTypeOfClass.size = 32 ∧
    Gen.generalCategoryOfClass.isShaped = true ∧ Gen.generalCategoryOfClass.half = 4096 := by decide +kernel

theorem testBit_bitPoints {db : Database} (hdb : db ∈ editions) (hc : db.classesTable.isShaped = true) {t : Table} (ht : t.isShaped = true ∧ t.half = 4096) {c : Nat}
    (hlt : c < 0x200000) (i : Nat) : (db.bitPoints t i).testBit c = (t.get (db.classOf c)).testBit i := by
  obtain ⟨hh, hz, _⟩ := shapes_of_editions db hdb
  rw [bitPoints, testBit_points hc hh hz ht]; simp [hlt]

/-- Two numbers below a power of 2 whose bits are the same are the same. -/
theorem eq_of_testBit {a b n : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : ∀ i < n, a.testBit i = b.testBit i) : a = b :=
  Nat.eq_of_testBit_eq fun i => by
    by_cases hi : i < n
    · exact h i hi
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- A code point that a version has is one of the first 110000, and so below 200000. -/
theorem lt_of_isAssigned {db : Database} (hdb : db ∈ editions) {c : Nat} (hc : db.isAssigned c = true) : c < 0x200000 := by
  refine Decidable.byContradiction fun hlt => ?_
  have hb : Nat.blt c (Nat.add db.classesTable.half db.classesTable.half) = false := by
    rw [(shapes_of_editions db hdb).1, Bool.eq_false_iff]; intro hb; have : c < 0x100000 + 0x100000 := Nat.blt_eq.mp hb; omega
  have h0 : db.classOf c = 0 := by rw [classOf, Table.get, hb]; rfl
  rw [isAssigned, generalCategory, h0] at hc
  exact absurd hc (by decide +kernel)

theorem v17_mem : v17_0_0 ∈ editions := by simp [editions]
theorem v18_mem : v18_0_0 ∈ editions := by simp [editions]

/-- What a code point that 17.0.0 has is in 18.0.0: the same class, the same type and the same number in the table of mappings. -/
theorem kept {c : Nat} (hc : v17_0_0.isAssigned c = true) : v18_0_0.canonicalCombiningClass c = v17_0_0.canonicalCombiningClass c ∧
    v18_0_0.decompositionType c = v17_0_0.decompositionType c ∧ v18_0_0.decompositionMappingTable.get c = v17_0_0.decompositionMappingTable.get c ∧
    ∀ d ∈ textOf (v17_0_0.decompositionMappingTable.get c), v17_0_0.decompositionMappingTable.get c ≠ 0 → v17_0_0.isAssigned d = true := by
  have hlt := lt_of_isAssigned v17_mem hc
  have h := classes_are_kept
  simp only [keepsClasses, withNumber_eq, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, ⟨⟨hk, ht⟩, _⟩⟩ := h
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := tables_of_classes
  have hown : v17_0_0.assignedPoints.testBit c = true := by
    obtain ⟨hh, hz, _⟩ := shapes_of_editions _ v17_mem
    rw [assignedPoints, testBit_points h1 hh hz ⟨t7, t8⟩, Bool.and_eq_true]; exact ⟨by simp [hlt], hc⟩
  have same {t : Table} (hs : t.isShaped = true ∧ t.half = 4096) {n : Nat} (hz : t.size = 2 ^ n)
      (ha : (List.range n).all (fun i => Nat.beq (Nat.land (Nat.xor (v17_0_0.bitPoints t i) (v18_0_0.bitPoints t i)) v17_0_0.assignedPoints) 0) = true) :
      t.get (v18_0_0.classOf c) = t.get (v17_0_0.classOf c) := by
    refine eq_of_testBit (n := n) (hz ▸ Table.get_lt hs.1 _) (hz ▸ Table.get_lt hs.1 _) fun i hi => ?_
    have := congrArg (·.testBit c) (Nat.eq_of_beq_eq_true (List.all_eq_true.1 ha i (List.mem_range.2 hi)))
    simp only [testBit_land, Nat.zero_testBit, hown, Bool.and_true] at this
    have : ((v17_0_0.bitPoints t i) ^^^ (v18_0_0.bitPoints t i)).testBit c = false := this
    rw [Nat.testBit_xor, testBit_bitPoints v17_mem h1 hs hlt, testBit_bitPoints v18_mem h2 hs hlt] at this
    cases ha : (t.get (v17_0_0.classOf c)).testBit i <;> cases hb : (t.get (v18_0_0.classOf c)).testBit i <;> simp_all
  have hr17 := mappings_are_right _ v17_mem
  have hr18 := mappings_are_right _ v18_mem
  simp only [mappingsAreRight, Bool.and_eq_true] at hr17 hr18
  have hget : v18_0_0.decompositionMappingTable.get c = v17_0_0.decompositionMappingTable.get c := by
    by_cases h0 : v17_0_0.decompositionMappingTable.get c = 0
    · by_cases h0' : v18_0_0.decompositionMappingTable.get c = 0
      · rw [h0, h0']
      · have := Table.check_spec hr18.1.1 hr18.1.2 mappings_are_no_others h0'
        rw [isKeptMapping, hc, Bool.not_true, Bool.or_false] at this
        exact (Nat.eq_of_beq_eq_true this).symm
    · have := Table.check_spec hr17.1.1 hr17.1.2 mappings_are_kept h0
      rw [keepsMapping, Bool.and_eq_true] at this
      exact Nat.eq_of_beq_eq_true this.1
  refine ⟨same ⟨t1, t2⟩ (n := 8) (by rw [t3]) hk, congrArg DecompositionType.ofNat (same ⟨t4, t5⟩ (n := 5) (by rw [t6]) ht), hget, fun d hd h0 => ?_⟩
  have := Table.check_spec hr17.1.1 hr17.1.2 mappings_are_kept h0
  rw [keepsMapping, Bool.and_eq_true] at this
  exact List.all_eq_true.1 this.2 d hd

theorem isAssigned_jamo {c : Nat} (h : (Hangul.mapping? c).isSome = true ∨ (0x1100 ≤ c ∧ c - 0x1100 < 19) ∨ (0x1161 ≤ c ∧ c - 0x1161 < 21) ∨ (0x11A8 ≤ c ∧ c - 0x11A8 < 27)) :
    v17_0_0.isAssigned c = true := by
  have hk := classes_are_kept
  simp only [keepsClasses, withNumber_eq, Bool.and_eq_true] at hk
  obtain ⟨⟨h1, _⟩, ⟨_, hw⟩⟩ := hk
  obtain ⟨_, _, _, _, _, _, t7, t8⟩ := tables_of_classes
  have := of_isWithin hw (i := c) (by
    simp only [testBit_lor, testBit_syllables, testBit_from, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]; exact h)
  obtain ⟨hh, hz, _⟩ := shapes_of_editions _ v17_mem
  rw [assignedPoints, testBit_points h1 hh hz ⟨t7, t8⟩, Bool.and_eq_true] at this
  exact this.2

/-- 18.0.0 has of the code points of 17.0.0 what the forms take from a version. -/
theorem agrees : v17_0_0.Agrees v18_0_0 (v17_0_0.isAssigned · = true) where
  mapping {k c} hc := by
    obtain ⟨_, ht, hg, _⟩ := kept hc
    rw [mapping?, mapping?]
    cases Hangul.mapping? c with
    | some _ => rfl
    | none =>
      dsimp only
      rw [show v18_0_0.decompositionMappingTable.sequence Gen.sequences c = v17_0_0.decompositionMappingTable.sequence Gen.sequences c by rw [Table.sequence, Table.sequence, hg], ht]
  isClosed {k c text} hc hm d hd := by
    rw [mapping?] at hm
    split at hm
    · next hh =>
      cases hm
      obtain ⟨i, rfl, hi, ⟨_, rfl⟩ | ⟨h0, rfl⟩⟩ := Hangul.mapping?_iff.1 hh <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hd <;> rcases hd with rfl | rfl
      · exact isAssigned_jamo (.inr (.inl (by omega)))
      · exact isAssigned_jamo (.inr (.inr (.inl (by omega))))
      · exact isAssigned_jamo (.inl (Option.isSome_iff_exists.2 ⟨_, Hangul.mapping?_iff.2 ⟨i / 28 * 28, rfl, by omega, .inl ⟨by omega, rfl⟩⟩⟩))
      · exact isAssigned_jamo (.inr (.inr (.inr (by omega))))
    · by_cases h0 : v17_0_0.decompositionMappingTable.get c = 0
      · rw [sequence_eq_none h0] at hm; cases hm
      · rw [sequence_eq h0] at hm
        dsimp only at hm
        split at hm
        · cases hm; exact (kept hc).2.2.2 d hd h0
        · cases hm
  combiningClass hc := (kept hc).1
  composite {l c} hl hc := by
    have hk := composites_are_kept
    simp only [keepsComposites, Bool.and_eq_true] at hk
    obtain ⟨ho, hn⟩ := hk
    have r17 := composites_are_right _ v17_mem
    have r18 := composites_are_right _ v18_mem
    rw [compositesAreRight, Bool.and_eq_true] at r17 r18
    have hf : v18_0_0.composites.find [l, c] = v17_0_0.composites.find [l, c] := by
      by_cases h0 : v17_0_0.composites.find [l, c] = 0
      · by_cases h0' : v18_0_0.composites.find [l, c] = 0
        · rw [h0, h0']
        · have := List.all_eq_true.1 hn _ ((Strings.find_iff r18.1 _ h0').1 rfl)
          simp only [List.any_cons, List.any_nil, Bool.or_false, hl, hc, Bool.not_true] at this
          exact (Nat.eq_of_beq_eq_true this).symm
      · have := List.all_eq_true.1 ho _ ((Strings.find_iff r17.1 _ h0).1 rfl)
        rw [Bool.and_eq_true] at this
        exact Nat.eq_of_beq_eq_true this.1
    rw [composite?, composite?, hf]
  isComposed {l c p} _ _ hp := by
    rcases composite?_cases v17_mem hp with hh | ⟨_, hm⟩
    · exact isAssigned_jamo (.inl (by rw [hh]; rfl))
    · have hk := composites_are_kept
      simp only [keepsComposites, Bool.and_eq_true] at hk
      have := List.all_eq_true.1 hk.1 _ hm
      rw [Bool.and_eq_true] at this
      exact this.2

/-- spec 061 FR20: UAX #15 §3/requirement-1, §3/prose-5 and §11/prose-3: 18.0.0 gives each text whose code points 17.0.0 has the forms that 17.0.0 gives it. [UAX #15: 3/prose-5/2; heading-17/requirement-2/2, 3; explains: 3/prose-5/1, 3; UAX #44: 5.10.1/prose-3/3] -/
theorem normalize_later (form : Form) {text : List Nat} (ht : ∀ c ∈ text, v17_0_0.isAssigned c = true) : v18_0_0.normalize form text = v17_0_0.normalize form text :=
  agrees.normalize form ht

/-- spec 061 FR20: UAX #15 §11/prose-5, §11.1/prose-2 and §11.1/prose-3: what is in a form by 17.0.0 and has only its characters is in that form by 18.0.0. [UAX #15: 3/requirement-1/2; explains: 3/requirement-1/1, 3, 6] -/
theorem isNormalized_later (form : Form) {text : List Nat} (ht : ∀ c ∈ text, v17_0_0.isAssigned c = true) : v18_0_0.isNormalized form text = v17_0_0.isNormalized form text := by
  rw [isNormalized, isNormalized, normalize_later form ht]

end Unicode.Database
