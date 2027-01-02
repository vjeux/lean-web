import Unicode.Encoding.Forms
import Unicode.Normalization.Occurrence

/-!
# How long a text gets by NFC (UAX #15 §9)

`length_nfc_le`: in no encoding NFC makes a text more than three times as long. Of a single character that is a look at the data. For a text it needs more, for NFD can give four characters for one: a Greek letter with a breathing, an accent and an iota
below it. But the breathing is always composed with its letter again, whatever marks the text has behind them, and so at most three are left of the four.
-/

namespace Unicode

/-- How many code units a code point has (tables 3-5 and 3-6, and D90): as many as `encodeValue` gives (`length_encodeValue`). -/
def EncodingForm.units : EncodingForm → Nat → Nat
  | utf8, c => if c < 0x80 then 1 else if c < 0x800 then 2 else if c < 0x10000 then 3 else 4
  | utf16, c => if c < 0x10000 then 1 else 2
  | utf32, _ => 1

/-- How many code units a text has. [UAX #15, explains: 9/prose-8/3, 4] -/
def EncodingForm.length (e : EncodingForm) : List Nat → Nat
  | [] => 0
  | c :: text => e.units c + e.length text

/-- How many units each composition saves at least. In UTF-8 that can be none: U+0044 and U+0307 have three, and so has U+1E0A. -/
def EncodingForm.savings : EncodingForm → Nat
  | utf8 => 0
  | utf16 | utf32 => 1

theorem EncodingForm.length_encodeValue (e : EncodingForm) (c : Nat) : (e.encodeValue c).length = e.units c := by
  unfold encodeValue units
  cases e <;> dsimp only <;> repeat' split
  all_goals rfl

theorem EncodingForm.length_append (e : EncodingForm) (a b : List Nat) : e.length (a ++ b) = e.length a + e.length b := by
  induction a with
  | nil => simp [length]
  | cons c a ih => simp [length, ih, Nat.add_assoc]

theorem EncodingForm.length_reverse (e : EncodingForm) (a : List Nat) : e.length a.reverse = e.length a := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [length, length_append, ih, Nat.add_comm]

namespace Database

variable {db : Database}

/-- The Greek letters that can have a breathing, an accent and an iota below at once. -/
def isLetter (c : Nat) : Bool := [0x391, 0x397, 0x3A9, 0x3B1, 0x3B7, 0x3C9].contains c

/-- The two breathings. -/
def isBreathing (c : Nat) : Bool := Nat.beq c 0x313 || Nat.beq c 0x314

/-- Whether a mark has a lower class than the breathings. -/
def isLow (db : Database) (c : Nat) : Bool := Nat.blt 0 (db.canonicalCombiningClass c) && Nat.blt (db.canonicalCombiningClass c) 230

/-- Whether a breathing comes behind such marks only. -/
def breathes (db : Database) : List Nat → Bool
  | [] => false
  | c :: rest => isBreathing c || (db.isLow c && db.breathes rest)

/-- How many of the letters have a breathing so. -/
def breathings (db : Database) : List Nat → Nat
  | [] => 0
  | c :: rest => (isLetter c && db.breathes rest).toNat + db.breathings rest

/-- Whether a text begins with a breathing. -/
def beginsWithBreathing : List Nat → Bool
  | [] => false
  | d :: _ => isBreathing d

/-- How many of the letters have a breathing right behind them. -/
def pairs : List Nat → Nat
  | [] => 0
  | c :: rest => (isLetter c && beginsWithBreathing rest).toNat + pairs rest

/-- What is checked of the letters and the breathings. -/
def lettersBreathe (db : Database) : Bool :=
  [0x391, 0x397, 0x3A9, 0x3B1, 0x3B7, 0x3C9].all fun c => db.isBoundary .nfc c && [0x313, 0x314].all fun m => (db.composite? c m).isSome && Nat.beq (db.canonicalCombiningClass m) 230

/-- What is checked of the composites: each has as many units less than its parts as `savings` says. -/
def compositesAreShort (db : Database) : Bool :=
  db.composites.toList.all fun (s, p) => match s with | [l, d] => [EncodingForm.utf8, .utf16, .utf32].all fun e => Nat.ble (e.units p + e.savings) (e.units l + e.units d) | _ => false

/-- What is checked of each character with a mapping: what it is decomposed to has at most three times as many units, when one unit for each breathing behind a letter doesn't count. -/
def isDecompositionShort (db : Database) (c _ : Nat) : Bool :=
  withList (db.decompose false c) fun text => [EncodingForm.utf8, .utf16, .utf32].all fun e => Nat.ble (e.length text) (3 * e.units c + e.savings * pairs text)
where
  /-- The same function, of a list that is calculated first. -/
  withList (text : List Nat) (f : List Nat → Bool) : Bool := match text with | [] => f [] | c :: text => f (c :: text)

set_option maxRecDepth 8000 in
theorem letters_breathe : ∀ db ∈ editions, (db.lettersBreathe && db.compositesAreShort) = true := of_editions (by decide +kernel) (by decide +kernel)

/-- The classes whose mapping is a canonical one, each as a bit. -/
def canonicalClasses : Nat := Gen.decompositionTypeOfClass.bits fun n => (DecompositionType.ofNat n).isApplied false

/-- `isDecompositionShort` where a mapping is a canonical one. Any other character is its own canonical decomposition, which nobody has to calculate; that is so of two thirds of them. -/
def isShortWhereCanonical (db : Database) (canonical c n : Nat) : Bool := match isIn canonical (db.classOf c) with
  | false => true
  | true => db.isDecompositionShort c n

-- The kernel takes the characters in parts, for all of them at once would need more memory than a small machine has.
theorem first_decompositions_are_short : ∀ db ∈ editions, (withNumber canonicalClasses fun own => db.decompositionMappingTable.checkWithin 0 0xF900 (db.isShortWhereCanonical own)) = true :=
  of_editions (by decide +kernel) (by decide +kernel)

theorem last_decompositions_are_short : ∀ db ∈ editions, (withNumber canonicalClasses fun own => db.decompositionMappingTable.checkFrom 0xF900 (db.isShortWhereCanonical own)) = true :=
  of_editions (by decide +kernel) (by decide +kernel)

theorem decompositions_are_short (db : Database) (h : db ∈ editions) : db.decompositionMappingTable.check (db.isShortWhereCanonical canonicalClasses) = true := by
  have h1 := first_decompositions_are_short db h
  have h2 := last_decompositions_are_short db h
  rw [withNumber_eq] at h1 h2
  exact Table.check_of_parts h1 h2

/-! ## What the checks say -/

theorem editions_breathe (h : db ∈ editions) {c : Nat} (hc : isLetter c = true) : db.isBoundary .nfc c = true ∧
    ∀ m, isBreathing m = true → (db.composite? c m).isSome = true ∧ db.canonicalCombiningClass m = 230 := by
  have := letters_breathe db h
  rw [Bool.and_eq_true, lettersBreathe, List.all_eq_true] at this
  have hm : c ∈ [0x391, 0x397, 0x3A9, 0x3B1, 0x3B7, 0x3C9] := by rw [isLetter] at hc; simpa using hc
  have hc := this.1 c hm
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hc
  refine ⟨hc.1, fun m hm => ?_⟩
  simp only [isBreathing, Bool.or_eq_true] at hm
  rcases hm with hm | hm <;> rw [Nat.eq_of_beq_eq_true hm]
  · exact ⟨hc.2.1.1, Nat.eq_of_beq_eq_true hc.2.1.2⟩
  · exact ⟨hc.2.2.1, Nat.eq_of_beq_eq_true hc.2.2.2⟩

theorem isStarter_of_isLetter (h : db ∈ editions) {c : Nat} (hc : isLetter c = true) : db.isStarter c = true := by
  have := (editions_breathe h hc).1
  rw [isBoundary, Bool.and_eq_true] at this
  exact this.1

theorem isLetter_of_composite? (h : db ∈ editions) {l c p : Nat} (hp : db.composite? l c = some p) : isLetter c = false := by
  rw [Bool.eq_false_iff]; intro hc
  have := (editions_breathe h hc).1
  rw [isBoundary, Bool.and_eq_true, decide_eq_true_iff] at this
  rw [(editions_are_quick h).isInert rfl this.2 l] at hp; cases hp

/-- The jamo and the syllables have three units in UTF-8 and one in the others. -/
theorem units_hangul (e : EncodingForm) {x : Nat} (h1 : 0x1100 ≤ x) (h2 : x < 0x10000) : e.units x = (match e with | .utf8 => 3 | _ => 1) := by
  cases e with
  | utf8 => simp only [EncodingForm.units]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
  | utf16 => simp only [EncodingForm.units]; rw [ite_eq_left h2]
  | utf32 => rfl

/-- A composition saves as many units as `savings` says. -/
theorem units_composite (h : db ∈ editions) (e : EncodingForm) {l c p : Nat} (hp : db.composite? l c = some p) : e.units p + e.savings ≤ e.units l + e.units c := by
  rcases composite?_cases h hp with hh | ⟨_, hm⟩
  · obtain ⟨i, rfl, hi, ⟨_, h⟩ | ⟨_, h⟩⟩ := Hangul.mapping?_iff.1 hh <;> simp only [List.cons.injEq, and_true] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      rw [units_hangul e (by omega) (by omega), units_hangul e (by omega) (by omega), units_hangul e (by omega) (by omega)] <;> cases e <;> decide
  · have := letters_breathe db h
    rw [Bool.and_eq_true, compositesAreShort, List.all_eq_true] at this
    have := List.all_eq_true.1 (this.2 _ hm) e (by cases e <;> simp)
    exact Nat.ble_eq.mp this

/-- A character is decomposed to three times as many units at most, when one for each breathing behind a letter doesn't count. -/
theorem length_decompose (h : db ∈ editions) (e : EncodingForm) (c : Nat) : e.length (db.decompose false c) ≤ 3 * e.units c + e.savings * pairs (db.decompose false c) := by
  have alone {d : Nat} (hd : db.isAlone d = true) : db.decompose false d = [d] := decompose_of_none (mapping?_of_isAlone hd _)
  have hj := jamo_are_alone db h
  simp only [jamoAreAlone, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hj
  have hn := editions_are_normalizing h
  cases hh : Hangul.mapping? c with
  | some text =>
    have hm (s : Nat) {t : List Nat} (ht : Hangul.mapping? s = some t) : db.mapping? false s = some t := by rw [mapping?, ht]
    have lv {i : Nat} (hi : i < 11172) (h0 : i % 28 = 0) : db.decompose false (0xAC00 + i) = [0x1100 + i / 588, 0x1161 + i % 588 / 28] := by
      rw [hn.decompose_of_mapping (hm _ (Hangul.mapping?_iff.2 ⟨i, rfl, hi, .inl ⟨h0, rfl⟩⟩))]
      simp [alone (hj.1.1 (i / 588) (by omega)), alone (hj.1.2 (i % 588 / 28) (by omega))]
    suffices e.length (db.decompose false c) ≤ 3 * e.units c by omega
    obtain ⟨i, rfl, hi, ⟨h0, _⟩ | ⟨h0, ht⟩⟩ := Hangul.mapping?_iff.1 hh
    · rw [lv hi h0]
      simp only [EncodingForm.length]
      rw [units_hangul e (x := 0x1100 + i / 588) (by omega) (by omega), units_hangul e (x := 0x1161 + i % 588 / 28) (by omega) (by omega),
        units_hangul e (x := 0xAC00 + i) (by omega) (by omega)]; omega
    · rw [hn.decompose_of_mapping (hm _ hh), ht, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, lv (by omega) (by omega), alone (hj.2 (i % 28) (by omega))]
      simp only [EncodingForm.length, List.cons_append, List.nil_append]
      rw [units_hangul e (x := 0x1100 + _) (by omega) (by omega), units_hangul e (x := 0x1161 + _) (by omega) (by omega), units_hangul e (x := 0x11A7 + _) (by omega) (by omega),
        units_hangul e (x := 0xAC00 + _) (by omega) (by omega)]; omega
  | none =>
    by_cases h0 : db.decompositionMappingTable.get c = 0
    · rw [decompose_of_none (by rw [mapping?, hh, sequence_eq_none h0]), EncodingForm.length, EncodingForm.length]; omega
    · have hr := mappings_are_right db h
      simp only [mappingsAreRight, Bool.and_eq_true] at hr
      have := Table.check_spec hr.1.1 hr.1.2 (decompositions_are_short db h) h0
      rw [isShortWhereCanonical, canonicalClasses, isIn_eq, Table.testBit_bits marks_are_canonical.2.1, marks_are_canonical.2.2.2.1, decide_eq_true (db.classOf_lt c), Bool.true_and] at this
      split at this
      · next hn =>
        have hm : db.mapping? false c = none := by rw [mapping?, hh, sequence_eq h0]; dsimp only; rw [show (db.decompositionType c).isApplied false = false from hn]
        rw [decompose_of_none hm, EncodingForm.length, EncodingForm.length]; omega
      have hw (text : List Nat) (f : List Nat → Bool) : isDecompositionShort.withList text f = f text := by cases text <;> rfl
      rw [isDecompositionShort, hw] at this
      exact Nat.ble_eq.mp (List.all_eq_true.1 this e (by cases e <;> simp))

/-! ## The ordering keeps the breathings -/

theorem breathes_insert (h : db ∈ editions) {a : Nat} {rest : List Nat} (hb : db.breathes (a :: rest) = true) : db.breathes (db.insert a rest) = true := by
  have hl := (editions_breathe h (c := 0x391) (by decide)).2
  induction rest with
  | nil => exact hb
  | cons b rest ih =>
    rw [insert]
    cases hr : db.isReorderable a b with
    | false => exact hb
    | true =>
      obtain ⟨h0, h1⟩ := db.isReorderable_iff.1 hr
      have ha : db.canonicalCombiningClass a ≤ 230 := by
        simp only [breathes, Bool.or_eq_true, Bool.and_eq_true] at hb
        rcases hb with hb | ⟨hb, _⟩
        · rw [(hl a hb).2]; exact Nat.le_refl _
        · rw [isLow, Bool.and_eq_true] at hb; have := Nat.blt_eq.mp hb.2; omega
      have hlow : db.isLow b = true := by rw [isLow, Bool.and_eq_true]; exact ⟨Nat.blt_eq.mpr h0, Nat.blt_eq.mpr (by omega)⟩
      have hnb : isBreathing b = false := by rw [Bool.eq_false_iff]; intro hb'; have := (hl b hb').2; omega
      dsimp only
      rw [breathes, hlow, hnb, Bool.false_or, Bool.true_and]
      refine ih ?_
      rw [breathes, breathes, hlow, hnb, Bool.false_or, Bool.true_and] at hb
      rw [breathes]; exact hb

theorem breathes_order (h : db ∈ editions) {text : List Nat} (hb : db.breathes text = true) : db.breathes (db.order text) = true := by
  induction text with
  | nil => exact hb
  | cons a rest ih =>
    rw [order]
    refine breathes_insert h ?_
    rw [breathes, Bool.or_eq_true, Bool.and_eq_true] at hb ⊢
    exact hb.imp id fun hb => ⟨hb.1, ih hb.2⟩

theorem toNat_le_toNat {a b : Bool} (h : a = true → b = true) : a.toNat ≤ b.toNat := by cases a <;> cases b <;> simp_all

theorem breathings_insert (h : db ∈ editions) (a : Nat) (rest : List Nat) : db.breathings (a :: rest) ≤ db.breathings (db.insert a rest) := by
  induction rest with
  | nil => exact Nat.le_refl _
  | cons b rest ih =>
    rw [insert]
    cases hr : db.isReorderable a b with
    | false => exact Nat.le_refl _
    | true =>
      have no {c : Nat} (hc : db.isStarter c = false) : isLetter c = false := by rw [Bool.eq_false_iff]; intro hl; rw [isStarter_of_isLetter h hl] at hc; cases hc
      have hsb : db.isStarter b = false := by rw [Bool.eq_false_iff]; intro hs; rw [isReorderable_before hs] at hr; cases hr
      have hsa : db.isStarter a = false := by rw [Bool.eq_false_iff]; intro hs; rw [isReorderable_starter hs] at hr; cases hr
      dsimp only
      rw [breathings, breathings, no hsa, no hsb] at *
      rw [breathings, no hsb]
      simp only [Bool.false_and, Bool.toNat_false, Nat.zero_add] at ih ⊢
      exact ih

theorem breathings_order (h : db ∈ editions) (text : List Nat) : db.breathings text ≤ db.breathings (db.order text) := by
  induction text with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    refine Nat.le_trans (Nat.add_le_add (toNat_le_toNat (fun hb => ?_)) ih) (breathings_insert h a (db.order rest))
    rw [Bool.and_eq_true] at hb ⊢
    exact ⟨hb.1, breathes_order h hb.2⟩

theorem pairs_le_breathings (db : Database) (text : List Nat) : pairs text ≤ db.breathings text := by
  induction text with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    refine Nat.add_le_add (toNat_le_toNat fun hb => ?_) ih
    rw [Bool.and_eq_true] at hb ⊢
    refine ⟨hb.1, ?_⟩
    cases rest with
    | nil => cases hb.2
    | cons d rest => rw [breathes, show isBreathing d = true from hb.2, Bool.true_or]

theorem pairs_append (a b : List Nat) : pairs a + pairs b ≤ pairs (a ++ b) := by
  induction a with
  | nil => simp [pairs]
  | cons c a ih =>
    have : (isLetter c && beginsWithBreathing a).toNat ≤ (isLetter c && beginsWithBreathing (a ++ b)).toNat := by
      refine toNat_le_toNat fun hb => ?_
      cases a with
      | nil => simp [beginsWithBreathing] at hb
      | cons d a => exact hb
    simp only [List.cons_append, pairs]; omega

/-! ## The composition -/

theorem length_insert' (e : EncodingForm) (a : Nat) (rest : List Nat) : e.length (db.insert a rest) = e.units a + e.length rest := by
  induction rest with
  | nil => rfl
  | cons b rest ih =>
    rw [insert]; split
    · rw [EncodingForm.length, ih, EncodingForm.length]; omega
    · rfl

theorem length_order' (e : EncodingForm) (text : List Nat) : e.length (db.order text) = e.length text := by
  induction text with
  | nil => rfl
  | cons a rest ih => rw [order, length_insert', ih]; rfl

/-- What the composition gives behind a starter has at least so many units less than what it had as the letters with a breathing save. -/
theorem length_composeAfter (h : db ∈ editions) (e : EncodingForm) (rest : List Nat) (l : Nat) (between : List Nat) :
    e.length (db.composeAfter l between rest) + e.savings * ((isLetter l && between.all db.isLow && db.breathes rest).toNat + db.breathings rest) ≤
      e.units l + e.length between + e.length rest := by
  have le_one (b : Bool) : e.savings * b.toNat ≤ e.savings := by cases b <;> simp
  have hl := fun c hc => (editions_breathe h (c := 0x391) (by decide)).2 c hc |>.2
  induction rest generalizing l between with
  | nil => simp [composeAfter, breathes, breathings, EncodingForm.length, EncodingForm.length_reverse]
  | cons c rest ih =>
    rw [composeAfter]
    have step (hc : db.isBlocked between c = true ∨ db.composite? l c = none) :
        e.length (match db.isStarter c with | true => l :: (between.reverse ++ db.composeAfter c [] rest) | false => db.composeAfter l (c :: between) rest) +
          e.savings * ((isLetter l && between.all db.isLow && db.breathes (c :: rest)).toNat + db.breathings (c :: rest)) ≤ e.units l + e.length between + e.length (c :: rest) := by
      cases hs : db.isStarter c with
      | true =>
        have h0 : db.canonicalCombiningClass c = 0 := Nat.eq_of_beq_eq_true hs
        have hb : db.breathes (c :: rest) = false := by
          have h1 : isBreathing c = false := by rw [Bool.eq_false_iff]; intro hb; have := hl c hb; omega
          rw [breathes, h1, isLow, h0]; rfl
        have := ih c []
        simp only [List.all_nil, Bool.and_true, EncodingForm.length, Nat.add_zero] at this
        rw [hb, breathings, Bool.and_false]
        simp only [EncodingForm.length, EncodingForm.length_append, EncodingForm.length_reverse, Bool.toNat_false, Nat.zero_add]
        omega
      | false =>
        have hc' : isLetter c = false := by rw [Bool.eq_false_iff]; intro hl; rw [isStarter_of_isLetter h hl] at hs; cases hs
        have := ih l (c :: between)
        have hle : (isLetter l && between.all db.isLow && db.breathes (c :: rest)).toNat ≤ (isLetter l && (c :: between).all db.isLow && db.breathes rest).toNat := by
          refine toNat_le_toNat fun hb => ?_
          simp only [Bool.and_eq_true] at hb
          obtain ⟨⟨h1, h2⟩, h3⟩ := hb
          rw [breathes, Bool.or_eq_true, Bool.and_eq_true] at h3
          rcases h3 with h3 | ⟨h3, h4⟩
          · obtain ⟨h5, h6⟩ := (editions_breathe h h1).2 c h3
            rcases hc with hc | hc
            · obtain ⟨b, hb, hb'⟩ := List.any_eq_true.1 hc
              have h7 := List.all_eq_true.1 h2 b hb
              rw [isLow, Bool.and_eq_true] at h7
              have h8 := Nat.blt_eq.mp h7.1
              have h9 := Nat.blt_eq.mp h7.2
              rw [Bool.or_eq_true, h6] at hb'
              rcases hb' with hb' | hb'
              · have := Nat.eq_of_beq_eq_true hb'; omega
              · have := Nat.ble_eq.mp hb'; omega
            · rw [hc] at h5; cases h5
          · simp only [h1, List.all_cons, h3, h2, h4, Bool.and_true]
        have hle := Nat.mul_le_mul_left e.savings hle
        rw [breathings, hc', Bool.false_and, Bool.toNat_false, Nat.zero_add]
        simp only [EncodingForm.length, Nat.mul_add] at this ⊢
        omega
    split
    · next p hb hp =>
      have h1 := ih p between
      have h2 := units_composite h e hp
      have h3 := le_one (isLetter l && between.all db.isLow && db.breathes (c :: rest))
      rw [breathings, isLetter_of_composite? h hp, Bool.false_and, Bool.toNat_false, Nat.zero_add]
      simp only [EncodingForm.length, Nat.mul_add] at h1 ⊢
      omega
    · next hno =>
      refine step ?_
      cases hb : db.isBlocked between c with
      | true => exact .inl rfl
      | false =>
        cases hp : db.composite? l c with
        | none => exact .inr rfl
        | some p => exact absurd hp (hno p hb)

theorem length_compose (h : db ∈ editions) (e : EncodingForm) (text : List Nat) : e.length (db.compose text) + e.savings * db.breathings text ≤ e.length text := by
  induction text with
  | nil => simp [compose, breathings]
  | cons c rest ih =>
    rw [compose]
    cases hs : db.isStarter c with
    | true =>
      have := length_composeAfter h e rest c []
      simpa [EncodingForm.length, breathings] using this
    | false =>
      have hc' : isLetter c = false := by rw [Bool.eq_false_iff]; intro hl; rw [isStarter_of_isLetter h hl] at hs; cases hs
      rw [breathings, hc', Bool.false_and, Bool.toNat_false, Nat.zero_add]
      simp only [EncodingForm.length]
      omega

/-- spec 061 FR20: UAX #15 §9/prose-8: NFC makes a text at most three times as long, in UTF-8, in UTF-16 and in UTF-32. [UAX #15: 9/prose-8/1, 2; explains: 9/prose-8/3, 4] -/
theorem length_nfc_le (h : db ∈ editions) (e : EncodingForm) (text : List Nat) : e.length (db.normalize .nfc text) ≤ 3 * e.length text := by
  have all : e.length (text.flatMap (db.decompose false)) ≤ 3 * e.length text + e.savings * pairs (text.flatMap (db.decompose false)) := by
    induction text with
    | nil => simp [EncodingForm.length]
    | cons c text ih =>
      have h1 := length_decompose h e c
      have h2 := Nat.mul_le_mul_left e.savings (pairs_append (db.decompose false c) (text.flatMap (db.decompose false)))
      rw [Nat.mul_add] at h2
      rw [List.flatMap_cons, EncodingForm.length_append, EncodingForm.length]
      omega
  have h1 := length_compose h e (db.decomposition false text)
  have h2 := Nat.mul_le_mul_left e.savings (Nat.le_trans (pairs_le_breathings db (text.flatMap (db.decompose false))) (breathings_order h _))
  rw [show db.normalize .nfc text = db.compose (db.decomposition false text) from rfl]
  have h3 : e.length (db.decomposition false text) = e.length (text.flatMap (db.decompose false)) := length_order' e _
  rw [decomposition] at h1 h3 ⊢
  omega

end Database
end Unicode
