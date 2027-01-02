import Unicode.Normalization.Occurrence

/-!
# What is left when everything is composed, and where a text can be parted (UAX #15 §1.3, §9.1)

`noPair_compose`: the Canonical Composition Algorithm leaves no pair that it could compose, though it goes through a text only once. `IsStable` is what §9.1 asks of a stable code point, and `concatenateAt_eq` that two texts in a form can be parted at
such code points.
-/

namespace Unicode.Database

variable {db : Database}

/-! ## No pair is left (§1.3) -/

/-- Whether a text has no starter with a character behind it that is not blocked from it and has a primary composite with it (chapter 3, D117, R2). -/
def NoPair (db : Database) (text : List Nat) : Prop :=
  ∀ before l between c after, text = before ++ l :: (between ++ c :: after) → db.isStarter l = true → db.isBlocked between c = false → db.composite? l c = none

/-- What is checked of the composites of the table: the second part has no mapping; and where the first part is composed itself, a mark that goes with the whole does not stand before the one that the first part ends with. -/
def pairsAreFound (db : Database) : Bool := db.composites.toList.all fun (s, _) => match s with
  | [l, d] => (db.mapping? false d).isNone && match db.mapping? false l with
    | some [_, c] => !(Nat.blt 0 (db.canonicalCombiningClass d) && Nat.blt (db.canonicalCombiningClass d) (db.canonicalCombiningClass c))
    | _ => true
  | _ => false

set_option maxRecDepth 8000 in
theorem pairs_are_found : ∀ db ∈ editions, db.pairsAreFound = true := of_editions (by decide +kernel) (by decide +kernel)

/-- What is composed with something before it is no composite. -/
theorem mapping?_second (h : db ∈ editions) {l d p : Nat} (hp : db.composite? l d = some p) : db.mapping? false d = none := by
  rcases composite?_cases h hp with hh | ⟨_, hm⟩
  · exact mapping?_of_hangul h hh _
  · have := List.all_eq_true.1 (pairs_are_found db h) _ hm
    simp only [Bool.and_eq_true] at this
    exact Option.isNone_iff_eq_none.1 this.1

/-- A mark that was passed over is not composed with what the starter has become since. -/
theorem composite?_passed (h : db ∈ editions) {l c p b : Nat} (hp : db.composite? l c = some p) (h0 : 0 < db.canonicalCombiningClass b)
    (hb : db.canonicalCombiningClass b < db.canonicalCombiningClass c) : db.composite? p b = none := by
  cases hq : db.composite? p b with
  | none => rfl
  | some q =>
    rcases composite?_cases h hq with hh | ⟨_, hm⟩
    · have := Nat.eq_of_beq_eq_true (of_hangul h hh).2.1
      omega
    · have := List.all_eq_true.1 (pairs_are_found db h) _ hm
      have hl := (editions_are_normalizing h).ofComposite hp
      simp only [hl, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at this
      have h1 := Nat.blt_eq.mpr h0
      have h2 := Nat.blt_eq.mpr hb
      rcases this.2 with h | h
      · rw [h1] at h; cases h
      · rw [h2] at h; cases h

theorem of_not_isBlocked {between : List Nat} {c : Nat} (h : db.isBlocked between c = false) {b : Nat} (hb : b ∈ between) :
    0 < db.canonicalCombiningClass b ∧ db.canonicalCombiningClass b < db.canonicalCombiningClass c := by
  have := List.any_eq_false.1 h b hb
  simp only [Bool.or_eq_true, not_or, Nat.ble_eq, isStarter, Nat.beq_eq] at this
  omega

theorem isBlocked_of_starter {between : List Nat} {c : Nat} (hc : db.isStarter c = true) (hb : between ≠ []) : db.isBlocked between c = true := by
  cases h : db.isBlocked between c with
  | true => rfl
  | false => exact absurd (isBlocked_starter hc h) hb

theorem isBlocked_reverse (between : List Nat) (c : Nat) : db.isBlocked between.reverse c = db.isBlocked between c := by
  rw [isBlocked, isBlocked, List.any_reverse]

/-- What is known of the marks behind a starter: each is blocked from it by those before, or has no composite with it. -/
def Passed (db : Database) (l : Nat) (marks : List Nat) : Prop := ∀ before c after, marks = before ++ c :: after → db.isBlocked before c = true ∨ db.composite? l c = none

theorem noPair_composeAfter (h : db ∈ editions) {rest : List Nat} {l : Nat} (hl : db.isStarter l = true) {between : List Nat} (hs : ∀ b ∈ between, db.isStarter b = false)
    (hp : db.Passed l between.reverse) : ∃ x tail, db.composeAfter l between rest = x :: tail ∧ db.isStarter x = true ∧ (x = l ∨ (db.mapping? false x).isSome) ∧
      db.NoPair (db.composeAfter l between rest) := by
  induction rest generalizing l between with
  | nil =>
    rw [composeAfter]
    refine ⟨l, _, rfl, hl, .inl rfl, fun before l' btw c after he hl' hb => ?_⟩
    cases before with
    | nil =>
      have hi := List.cons.inj he
      rw [← hi.1]
      exact (hp _ _ _ hi.2).resolve_left (by rw [hb]; simp)
    | cons x before =>
      have : l' ∈ between.reverse := by rw [(List.cons.inj he).2]; simp
      rw [hs l' (by simpa using this)] at hl'; cases hl'
  | cons c rest ih =>
    rw [composeAfter]
    cases hb : db.isBlocked between c with
    | false =>
      cases hc : db.composite? l c with
      | some p =>
        dsimp only
        obtain ⟨x, tail, he, hx, hm, hn⟩ := ih (l := p) (between := between) ((editions_are_quick h).ofParts hc).2 hs fun before b after hb' => .inr (by
          obtain ⟨h0, h1⟩ := of_not_isBlocked hb (b := b) (by
            have : b ∈ between.reverse := by rw [hb']; simp
            simpa using this)
          exact composite?_passed h hc h0 h1)
        refine ⟨x, tail, he, hx, .inr ?_, hn⟩
        rcases hm with rfl | hm
        · rw [(editions_are_normalizing h).ofComposite hc]; rfl
        · exact hm
      | none => exact step (h := h) ih hl hs hp (.inr hc)
    | true =>
      dsimp only
      exact step (h := h) ih hl hs hp (.inl hb)
where
  step {db : Database} {h : db ∈ editions} {rest : List Nat} {c l : Nat} {between : List Nat}
      (ih : ∀ {l : Nat}, db.isStarter l = true → ∀ {between : List Nat}, (∀ b ∈ between, db.isStarter b = false) → db.Passed l between.reverse →
        ∃ x tail, db.composeAfter l between rest = x :: tail ∧ db.isStarter x = true ∧ (x = l ∨ (db.mapping? false x).isSome) ∧ db.NoPair (db.composeAfter l between rest))
      (hl : db.isStarter l = true) (hs : ∀ b ∈ between, db.isStarter b = false) (hp : db.Passed l between.reverse)
      (hc : db.isBlocked between c = true ∨ db.composite? l c = none) :
      ∃ x tail, (match db.isStarter c with
          | true => l :: (between.reverse ++ db.composeAfter c [] rest)
          | false => db.composeAfter l (c :: between) rest) = x :: tail ∧ db.isStarter x = true ∧ (x = l ∨ (db.mapping? false x).isSome) ∧
        db.NoPair (match db.isStarter c with
          | true => l :: (between.reverse ++ db.composeAfter c [] rest)
          | false => db.composeAfter l (c :: between) rest) := by
    cases hsc : db.isStarter c with
    | false =>
      dsimp only
      refine ih hl (by simpa [hsc] using hs) fun before b after he => ?_
      rw [List.reverse_cons] at he
      rcases List.append_eq_append_iff.1 he with ⟨x, hx, hy⟩ | ⟨x, hx, hy⟩
      · cases x with
        | nil =>
          simp at hx hy
          obtain ⟨rfl, _⟩ := hy
          rw [hx, isBlocked_reverse]; exact hc
        | cons y x => have := congrArg List.length hy; simp at this
      · cases x with
        | nil =>
          simp at hx hy
          obtain ⟨rfl, _⟩ := hy
          rw [← hx, isBlocked_reverse]; exact hc
        | cons y x =>
          obtain ⟨rfl, _⟩ := List.cons.inj hy
          exact hp _ _ _ hx
    | true =>
      dsimp only
      obtain ⟨x, tail, he, hx, hm, hn⟩ := ih hsc (between := []) (by simp) fun before b after hb => by simp at hb
      refine ⟨l, _, rfl, hl, .inl rfl, fun before l' btw c' after hq hl' hb => ?_⟩
      cases before with
      | nil =>
        have hi := List.cons.inj hq
        obtain ⟨hl0, hq1⟩ := hi
        subst hl0
        rw [he] at hq1
        rcases List.append_eq_append_iff.1 hq1 with ⟨y, hy, hz⟩ | ⟨y, hy, hz⟩
        · cases y with
          | nil =>
            simp at hy hz
            obtain ⟨rfl, _⟩ := hz
            subst hy
            have h0 : between = [] := by
              refine Decidable.byContradiction fun hne => ?_
              rw [isBlocked_of_starter hx (by simpa using hne)] at hb; cases hb
            subst h0
            rcases hm with rfl | hm
            · exact hc.resolve_left (by simp [isBlocked])
            · cases hq' : db.composite? l x with
              | none => rfl
              | some q => rw [mapping?_second h hq'] at hm; cases hm
          | cons z y =>
            obtain ⟨rfl, _⟩ := List.cons.inj hz
            have : db.isBlocked btw c' = true := List.any_eq_true.2 ⟨x, by rw [hy]; simp, by rw [hx]; rfl⟩
            rw [this] at hb; cases hb
        · cases y with
          | nil =>
            simp at hy hz
            obtain ⟨rfl, _⟩ := hz
            subst hy
            have h0 : between = [] := by
              refine Decidable.byContradiction fun hne => ?_
              rw [isBlocked_of_starter hx (by simpa using hne)] at hb; cases hb
            subst h0
            rcases hm with rfl | hm
            · exact hc.resolve_left (by simp [isBlocked])
            · cases hq' : db.composite? l c' with
              | none => rfl
              | some q => rw [mapping?_second h hq'] at hm; cases hm
          | cons z y =>
            obtain ⟨rfl, _⟩ := List.cons.inj hz
            exact (hp _ _ _ hy).resolve_left (by rw [hb]; simp)
      | cons z before =>
        have hq := (List.cons.inj hq).2
        rcases List.append_eq_append_iff.1 hq with ⟨y, hy, hz⟩ | ⟨y, hy, hz⟩
        · exact hn y l' btw c' after hz hl' hb
        · cases y with
          | nil => simp at hz; exact hn [] l' btw c' after hz.symm hl' hb
          | cons w y =>
            obtain ⟨rfl, _⟩ := List.cons.inj hz
            have : l' ∈ between.reverse := by rw [hy]; simp
            rw [hs l' (by simpa using this)] at hl'; cases hl'

/-- spec 061 FR20: UAX #15 §1.3/prose-4: behind the composition there is no pair left that could be composed. [UAX #15: 1.3/prose-4/5; Unicode Standard: 3.11.6/prose-26] -/
theorem noPair_compose (h : db ∈ editions) (text : List Nat) : db.NoPair (db.compose text) := by
  induction text with
  | nil => intro before l between c after he; simp [compose] at he
  | cons c rest ih =>
    rw [compose]
    cases hc : db.isStarter c with
    | true =>
      dsimp only
      obtain ⟨_, _, _, _, _, hn⟩ := noPair_composeAfter h (rest := rest) hc (between := []) (by simp) fun before b after hb => by simp at hb
      exact hn
    | false =>
      dsimp only
      intro before l between d after he hl hb
      cases before with
      | nil => obtain ⟨rfl, _⟩ := List.cons.inj he; rw [hc] at hl; cases hl
      | cons x before => exact ih before l between d after (List.cons.inj he).2 hl hb

/-! ## Stable code points (§9.1) -/

/-- UAX #15 §9.1/prose-2 to §9.1/prose-8: the five conditions of a stable code point, the last three of them for the forms that compose. That another character changes it is asked of one before it and of one behind it. [UAX #15: 9.1/prose-3, prose-4, prose-5, prose-6, prose-7] -/
structure IsStable (db : Database) (form : Form) (c : Nat) : Prop where
  isStarter : db.isStarter c = true
  alone : db.normalize form [c] = [c]
  neverSecond : form.isComposed = true → ∀ l, db.composite? l c = none
  neverFirst : form.isComposed = true → ∀ d, db.composite? c d = none
  behind : form.isComposed = true → ∀ d, (db.normalize form [d, c]).getLast? = some c
  before : form.isComposed = true → ∀ d, (db.normalize form [c, d]).head? = some c

/-- The composites of the table by their second parts. -/
def secondsOf (db : Database) : List (List Nat × Nat) := db.composites.toList.filterMap fun (s, p) => match s with | [l, d] => some ([l, p], d) | _ => none

/-- The composites with `Maybe` that become something else when one of three letters stands before them. -/
def changedBehind (db : Database) (form : Form) : List (List Nat × Nat) :=
  db.composites.toList.filter fun (_, p) => db.quickCheckOf form p == .Maybe && [0x1138B, 0x1611E, 0x16D63].any fun l => (db.normalize form [l, p]).getLast? != some p

/-- What is checked of the code points with `Maybe`, for both forms that compose: each is the second part of a composite, or is changed by a letter before it. -/
def maybesAreNotStable (db : Database) : Bool :=
  [Form.nfc, .nfkc].all fun form => isWithin (db.pointsOf form .Maybe)
    (Nat.lor (Nat.lor (compositePoints db.secondsOf) (compositePoints (db.changedBehind form))) (Nat.lor (rangePoints 0x1161 21) (rangePoints 0x11A8 27)))

set_option maxRecDepth 8000 in
/-- spec 061 FR20: UAX #15 §9.2/requirement-2: whatever has Maybe for NFC or NFKC is the second part of a composite, a character that changes with one before it, or a jamo behind another one. [UAX #15: 9.2/requirement-2/2] -/
theorem maybes_are_not_stable : ∀ db ∈ editions, db.maybesAreNotStable = true := of_editions (by decide +kernel) (by decide +kernel)

/-- spec 061 FR20: UAX #15 §9.1/prose-11, the other way round: a stable code point has the class 0 and the value Yes, so it is one of those at which `concatenate` parts a text. -/
theorem isBoundary_of_isStable (h : db ∈ editions) {form : Form} {c : Nat} (hc : db.IsStable form c) : db.isBoundary form c = true := by
  rw [isBoundary, hc.isStarter, Bool.true_and, decide_eq_true_iff]
  have own := quickCheckOf_of_mem h (form := form) (text := [c]) (c := c) (by rw [hc.alone]; simp)
  cases hq : db.quickCheckOf form c with
  | Yes => rfl
  | No => exact absurd hq own
  | Maybe =>
    have hf : form.isComposed = true := by
      have := db.classAgrees_of c
      simp only [classAgrees, Bool.and_eq_true, bne_iff_ne] at this
      cases form with
      | nfc | nfkc => rfl
      | nfd => exact absurd hq this.1.2
      | nfkd => exact absurd hq this.2
    obtain ⟨hh, hz, _⟩ := shapes_of_editions db h
    have hlt : c < 0x200000 := by
      refine Decidable.byContradiction fun hc => ?_
      have hb : Nat.blt c (Nat.add db.classesTable.half db.classesTable.half) = false := by
        rw [hh, Bool.eq_false_iff]; intro hb; have : c < 0x100000 + 0x100000 := Nat.blt_eq.mp hb; omega
      have h0 : db.classOf c = 0 := by rw [classOf, Table.get, hb]; rfl
      rw [quickCheckOf_eq, h0] at hq
      revert hq; cases form <;> decide +kernel
    have hs := sets_are_quick db h
    simp only [setsAreQuick, Bool.and_eq_true] at hs
    have hm : (db.pointsOf form .Maybe).testBit c = true := by
      rw [pointsOf, testBit_points hs.1.1 hh hz (classes_are_shaped.1 form), ← quickCheckOf_eq, hq]; simp [hlt]
    have hw := maybes_are_not_stable db h
    simp only [maybesAreNotStable, List.all_eq_true] at hw
    have := of_isWithin (hw form (by simpa using not_composed hf)) hm
    have ho := composites_are_right db h
    rw [compositesAreRight, Bool.and_eq_true] at ho
    -- What a pair of the table is composed to.
    have found {l d p : Nat} (hp : ([l, d], p) ∈ db.composites.toList) : ∃ q, db.composite? l d = some q := by
      obtain ⟨_, _, _, _, _, hne⟩ := Strings.bounds ho.1 hp
      unfold composite?
      split
      · exact ⟨_, rfl⟩
      · rw [(Strings.find_iff ho.1 [l, d] hne).2 hp]
        cases p with
        | zero => exact absurd rfl hne
        | succ p => exact ⟨_, rfl⟩
    simp only [testBit_lor, Bool.or_eq_true, testBit_from, Bool.and_eq_true, decide_eq_true_iff] at this
    rcases this with (hb | hb) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨s, hs⟩ := testBit_compositePoints hb
      obtain ⟨⟨s', p⟩, hp, he⟩ := List.mem_filterMap.1 hs
      dsimp only at he
      split at he
      · next l d =>
        cases he
        obtain ⟨q, hq'⟩ := found hp
        rw [hc.neverSecond hf l] at hq'; cases hq'
      · cases he
    · obtain ⟨s, hs⟩ := testBit_compositePoints hb
      have hl := (List.mem_filter.1 hs).2
      rw [Bool.and_eq_true, List.any_eq_true] at hl
      obtain ⟨_, l, _, hl⟩ := hl
      rw [hc.behind hf l] at hl; simp at hl
    · have e1 : 0x1100 = 0x1100 + 28 * (c - 0x1161) / 588 := by omega
      have e2 : c = 0x1161 + 28 * (c - 0x1161) % 588 / 28 := by omega
      have hm : Hangul.mapping? (0xAC00 + 28 * (c - 0x1161)) = some [0x1100, c] := Hangul.mapping?_iff.2 ⟨_, rfl, by omega, .inl ⟨by omega, by rw [← e1, ← e2]⟩⟩
      have hp : db.composite? 0x1100 c = some (0xAC00 + 28 * (c - 0x1161)) := by rw [composite?, Hangul.compose_iff.2 hm]
      rw [hc.neverSecond hf] at hp; cases hp
    · obtain ⟨t, rfl⟩ : ∃ t, c = 0x11A7 + t := ⟨c - 0x11A7, by omega⟩
      have e1 : t / 28 = 0 := by omega
      have e2 : t % 28 = t := by omega
      have hm : Hangul.mapping? (0xAC00 + t) = some [0xAC00, 0x11A7 + t] :=
        Hangul.mapping?_iff.2 ⟨t, rfl, by omega, .inr ⟨by omega, by rw [e1, e2, Nat.zero_mul, Nat.add_zero]⟩⟩
      have hp : db.composite? 0xAC00 (0x11A7 + t) = some (0xAC00 + t) := by rw [composite?, Hangul.compose_iff.2 hm]
      rw [hc.neverSecond hf] at hp; cases hp

/-- spec 061 FR20: UAX #15 §9.1/prose-11: a starter with the value Yes fulfills the first three of the five conditions. [UAX #15: 9.1/prose-11/1] -/
theorem isStable_first_three (h : db ∈ editions) {form : Form} {c : Nat} (hc : db.isBoundary form c = true) :
    db.isStarter c = true ∧ db.normalize form [c] = [c] ∧ (form.isComposed = true → ∀ l, db.composite? l c = none) := by
  have hb := hc
  rw [isBoundary, Bool.and_eq_true, decide_eq_true_iff] at hb
  refine ⟨hb.1, beq_iff_eq.1 (isNormalized_of_starters h (text := [c]) fun d hd => ?_), fun hf => (editions_are_quick h).isInert hf hb.2⟩
  rwa [List.mem_singleton.1 hd]

/-- Where a character is put into an ordered text: behind those of lower classes at its beginning. -/
theorem insert_spec (db : Database) (a : Nat) (rest : List Nat) : ∃ u v, rest = u ++ v ∧ db.insert a rest = u ++ a :: v ∧ ∀ x ∈ u, db.isReorderable a x = true := by
  induction rest with
  | nil => exact ⟨[], [], rfl, rfl, by simp⟩
  | cons b rest ih =>
    rw [insert]
    cases hr : db.isReorderable a b with
    | false => exact ⟨[], b :: rest, rfl, rfl, by simp⟩
    | true =>
      obtain ⟨u, v, h1, h2, h3⟩ := ih
      exact ⟨b :: u, v, by rw [h1]; rfl, by rw [h2]; rfl, by simpa [hr] using h3⟩

/-- A starter that composes with nothing behind it stays the first character. -/
theorem composeAfter_neverFirst {l : Nat} (hn : ∀ d, db.composite? l d = none) (between rest : List Nat) : (db.composeAfter l between rest).head? = some l := by
  induction rest generalizing between with
  | nil => rw [composeAfter]; rfl
  | cons c rest ih =>
    rw [composeAfter, hn c]
    cases db.isBlocked between c <;> cases db.isStarter c <;> first | rfl | exact ih _

/-- When a code point is stable, for NFC, of one that is decomposed to a starter and a mark: it has the class 0 and the value Yes, composes with nothing behind it, and its starter composes with no mark that the ordering puts before its own. -/
theorem isStable_of_pair (h : db ∈ editions) {c l d : Nat} (hb : db.isBoundary .nfc c = true) (hc : db.decompose false c = [l, d]) (hl : db.isStarter l = true) 
    (hp : db.composite? l d = some c) (hn : ∀ x, db.composite? c x = none) (hm : ∀ x, db.isReorderable d x = true → db.composite? l x = none) : db.IsStable .nfc c := by
  obtain ⟨h1, h2, h3⟩ := isStable_first_three h hb
  refine ⟨h1, h2, h3, fun _ => hn, fun _ x => ?_, fun _ x => ?_⟩
  · rw [show [x, c] = [x] ++ c :: [] from rfl, (editions_are_quick h).normalize_append hb, h2, List.getLast?_concat]
  · rw [show db.normalize .nfc [c, x] = db.compose (db.order ([c, x].flatMap (db.decompose false))) from rfl, List.flatMap_cons, hc, List.cons_append, order_starter hl, compose, hl,
      List.cons_append, List.nil_append, order]
    dsimp only
    obtain ⟨u, v, h4, h5, h6⟩ := db.insert_spec d (db.order ([x].flatMap (db.decompose false)))
    rw [h5]
    suffices ∀ between, (∀ b ∈ between, db.isReorderable d b = true) → (db.composeAfter l between (u ++ d :: v)).head? = some c from this [] (by simp)
    clear h4 h5
    induction u with
    | nil =>
      intro between hb'
      have : db.isBlocked between d = false := by
        rw [isBlocked, List.any_eq_false]
        intro b hb
        have := db.isReorderable_iff.1 (hb' b hb)
        simp only [Bool.or_eq_true, not_or, Nat.ble_eq, isStarter, Nat.beq_eq]
        omega
      rw [List.nil_append, composeAfter, this, hp]
      exact composeAfter_neverFirst hn between v
    | cons y u ih =>
      intro between hb'
      have hy := h6 y (by simp)
      have hs : db.isStarter y = false := by rw [Bool.eq_false_iff]; intro hs; rw [isReorderable_before hs] at hy; cases hy
      rw [List.cons_append, composeAfter, hm y hy, hs]
      cases db.isBlocked between y <;> exact ih (fun z hz => h6 z (List.mem_cons_of_mem y hz)) (y :: between) (by simpa [hy] using hb')

/-- A character that is the first part of no composite of the table, and is no first part of a Hangul syllable, composes with nothing behind it. -/
theorem composite?_none_of_table (h : db ∈ editions) {c : Nat} (hh : c < 0x1100) (ht : (db.composites.toList.all fun (s, _) => s.head? != some c) = true) (d : Nat) :
    db.composite? c d = none := by
  cases hp : db.composite? c d with
  | none => rfl
  | some p =>
    rcases composite?_cases h hp with hm | ⟨_, hm⟩
    · obtain ⟨i, _, _, ⟨_, e⟩ | ⟨_, e⟩⟩ := Hangul.mapping?_iff.1 hm <;> have := (List.cons.inj e).1 <;> omega
    · have := List.all_eq_true.1 ht _ hm
      simp at this

/-- spec 061 FR20: UAX #15 §9.1/prose-10: two texts in a form, parted at stable code points, are what the normalization of both together gives. [UAX #15: 9.1/prose-10/1, 3] -/
theorem concatenateAt_eq (h : db ∈ editions) {form : Form} {isStable : Nat → Bool} (hs : ∀ c, isStable c = true → db.IsStable form c) {a b : List Nat}
    (ha : db.isNormalized form a = true) (hb : db.isNormalized form b = true) : db.concatenateAt form isStable a b = db.normalize form (a ++ b) :=
  (editions_are_quick h).concatenateAt_eq (fun c hc => isBoundary_of_isStable h (hs c hc)) (beq_iff_eq.1 ha) (beq_iff_eq.1 hb)

end Unicode.Database
