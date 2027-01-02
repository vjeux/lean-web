import Unicode.Normalization.Occurrence

/-!
# Each part of a normalized text is normalized (UAX #15 §1.4)

Two texts in a form need not be in it one behind the other, but every part of a text in a form is in that form: `isNormalized_part`. The forms that decompose only need an ordered text of characters without mappings. For the others the Canonical Composition
Algorithm is followed from its state behind the first part (`compose_state`): a starter behind it that composed with its last one would leave too little to be decomposed to what the text has (`starter_apart`), and a mark at the end blocks nothing that the
ones before it have (`mark_apart`).
-/

namespace Unicode.Database

variable {db : Database}

/-! ## Characters of a text in a form that composes -/

/-- What is checked of the composites of the table: what each is decomposed to begins with a starter. -/
def compositesBeginWithStarters (db : Database) : Bool :=
  db.composites.toList.all fun (_, p) => [false, true].all fun k => match db.decompose k p with | x :: _ => db.isStarter x | [] => false

set_option maxRecDepth 8000 in
theorem composites_begin_with_starters : ∀ db ∈ editions, db.compositesBeginWithStarters = true := of_editions (by decide +kernel) (by decide +kernel)

/-- A character that can be in a form that composes has no mapping, or is a composite: of Hangul, or of the table. -/
theorem composite_of_mapping (h : db ∈ editions) {form : Form} {c : Nat} (hc : db.quickCheckOf form c ≠ .No) {text : List Nat} (hm : db.mapping? form.isCompatible c = some text) :
    (Hangul.mapping? c).isSome = true ∨ ∃ s, (s, c) ∈ db.composites.toList := by
  have hs : (db.mapping? form.isCompatible c).isSome = true := by rw [hm]; rfl
  exact ((of_setsAreQuick h form (lt_of_mapping h hs)).2 hs).resolve_left hc |>.2

theorem decompose_mark (h : db ∈ editions) {form : Form} {c : Nat} (hc : db.quickCheckOf form c ≠ .No) (hs : db.isStarter c = false) : db.decompose form.isCompatible c = [c] := by
  refine decompose_of_none ?_
  cases hm : db.mapping? form.isCompatible c with
  | none => rfl
  | some text =>
    rcases composite_of_mapping h hc hm with hh | ⟨s, hp⟩
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hh
      obtain ⟨l, d, rfl⟩ : ∃ l d, t = [l, d] := by obtain ⟨i, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ := Hangul.mapping?_iff.1 ht <;> exact ⟨_, _, h⟩
      rw [((of_hangul h ht).1 c (by simp)).1] at hs; cases hs
    · have := List.all_eq_true.1 (composites_are_quick db h) _ hp
      unfold isQuickComposite at this
      dsimp only at this
      split at this
      · simp only [Bool.and_eq_true] at this
        rw [this.1.2] at hs; cases hs
      · cases this

theorem decompose_starter (h : db ∈ editions) {form : Form} {c : Nat} (hc : db.quickCheckOf form c ≠ .No) (hs : db.isStarter c = true) :
    ∃ x xs, db.decompose form.isCompatible c = x :: xs ∧ db.isStarter x = true := by
  cases hm : db.mapping? form.isCompatible c with
  | none => exact ⟨c, [], decompose_of_none hm, hs⟩
  | some text =>
    rcases composite_of_mapping h hc hm with hh | ⟨s, hp⟩
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hh
      obtain ⟨l, d, rfl⟩ : ∃ l d, t = [l, d] := by obtain ⟨i, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ := Hangul.mapping?_iff.1 ht <;> exact ⟨_, _, h⟩
      have hy := (of_hangul h ht).1 c (by simp)
      have : db.quickCheckOf form c = .Yes := by
        cases form with
        | nfc => exact hy.2.1
        | nfkc => exact hy.2.2
        | nfd | nfkd =>
          have hg := (of_setsAreQuick h _ (lt_of_mapping h (by rw [hm]; rfl))).2 (by rw [hm]; rfl)
          rcases hg with hg | hg
          · exact absurd hg hc
          · cases hg.1
      obtain ⟨x, xs, hx, hx1, _⟩ := (editions_are_quick h).composeAfter_decompose _ (Nat.le_refl _) this hs
      exact ⟨x, xs, hx, hx1⟩
    · have := List.all_eq_true.1 (composites_begin_with_starters db h) _ hp
      have := List.all_eq_true.1 this form.isCompatible (by cases form.isCompatible <;> simp)
      split at this
      · next x xs hx => exact ⟨x, xs, hx, this⟩
      · cases this

/-! ## The state of the composition -/

theorem composeAfter_state (h : db.IsQuick) (rest : List Nat) {l : Nat} (hl : db.isStarter l = true) {between : List Nat} (hb : ∀ b ∈ between, db.isStarter b = false) :
    ∃ out l' between', db.isStarter l' = true ∧ (∀ b ∈ between', db.isStarter b = false) ∧ ∀ w, db.composeAfter l between (rest ++ w) = out ++ db.composeAfter l' between' w := by
  induction rest generalizing l between with
  | nil => exact ⟨[], l, between, hl, hb, fun _ => rfl⟩
  | cons c rest ih =>
    simp only [List.cons_append, composeAfter]
    split
    · next p _ hp => exact ih (h.ofParts hp).2 hb
    · cases hc : db.isStarter c with
      | true =>
        obtain ⟨out, l', b', h1, h2, h3⟩ := ih hc (between := []) (by simp)
        exact ⟨l :: (between.reverse ++ out), l', b', h1, h2, fun w => by simp [h3 w]⟩
      | false => exact ih hl (by simpa [hc] using hb)

/-- What the composition has done behind a text: it has no starter, and nothing was composed; or some characters are written, and the last starter is open, with the marks that were passed. -/
theorem compose_state (h : db.IsQuick) (text : List Nat) : (∀ c ∈ text, db.isStarter c = false) ∨
    ∃ out l between, db.isStarter l = true ∧ (∀ b ∈ between, db.isStarter b = false) ∧ ∀ w, db.compose (text ++ w) = out ++ db.composeAfter l between w := by
  induction text with
  | nil => exact .inl (by simp)
  | cons c text ih =>
    simp only [List.cons_append, compose]
    cases hc : db.isStarter c with
    | true => exact .inr (composeAfter_state h text hc (by simp))
    | false =>
      rcases ih with ih | ⟨out, l, between, h1, h2, h3⟩
      · exact .inl (by simpa [hc] using ih)
      · exact .inr ⟨c :: out, l, between, h1, h2, fun w => by simp [h3 w]⟩

/-- The first character that is written behind a state is decomposed to no less than the open starter. -/
theorem composeAfter_first (h : db.IsNormalizing) (k : Bool) (rest : List Nat) (l : Nat) (between : List Nat) :
    ∃ q tail, db.composeAfter l between rest = q :: tail ∧ (db.decompose k l).length ≤ (db.decompose k q).length := by
  induction rest generalizing l between with
  | nil => exact ⟨l, _, by rw [composeAfter], Nat.le_refl _⟩
  | cons c rest ih =>
    rw [composeAfter]
    split
    · next p _ hp =>
      obtain ⟨q, tail, he, hq⟩ := ih p between
      refine ⟨q, tail, he, Nat.le_trans ?_ hq⟩
      rw [h.decompose_composite k hp, List.length_append]; omega
    · split
      · exact ⟨l, _, rfl, Nat.le_refl _⟩
      · exact ih l (c :: between)

theorem length_decomposition (k : Bool) (text : List Nat) : (db.decomposition k text).length = (text.flatMap (db.decompose k)).length := by rw [decomposition, length_order]

theorem one_le_decompose (h : db.IsNormalizing) (k : Bool) (c : Nat) : 1 ≤ (db.decompose k c).length := by
  have := h.length_le k [c]
  rw [length_decomposition] at this
  simpa using this

/-! ## A starter behind a part -/

/-- A text in a form that composes, parted before a starter: both parts are in the form, and whatever stands behind a starter that is decomposed to the same first character, the first part is not touched. -/
theorem starter_apart (h : db ∈ editions) {form : Form} (hf : form.isComposed = true) {a : List Nat} {s : Nat} {b : List Nat} (hs : db.isStarter s = true)
    (hn : db.normalize form (a ++ s :: b) = a ++ s :: b) :
    (db.normalize form a = a ∧ db.normalize form (s :: b) = s :: b) ∧ ∀ b', db.normalize form (a ++ s :: b') = db.normalize form a ++ db.normalize form (s :: b') := by
  have hq := editions_are_quick h
  have hz := editions_are_normalizing h
  have hs' : db.quickCheckOf form s ≠ .No := quickCheckOf_of_mem h (text := a ++ s :: b) (by rw [hn]; simp)
  obtain ⟨x, xs, hx, hx1⟩ := decompose_starter h hs' hs
  have part (b' : List Nat) : db.decomposition form.isCompatible (a ++ s :: b') = db.decomposition form.isCompatible a ++ db.decomposition form.isCompatible (s :: b') ∧
      db.decomposition form.isCompatible (s :: b') = x :: db.order (xs ++ b'.flatMap (db.decompose form.isCompatible)) := by
    constructor
    · rw [decomposition, List.flatMap_append, order_append']
      · rfl
      · rw [List.flatMap_cons, hx]; exact hx1
    · rw [decomposition, List.flatMap_cons, hx, List.cons_append, order_starter hx1]
  have as (t : List Nat) : db.normalize form t = db.compose (db.decomposition form.isCompatible t) := by rw [normalize, hf]
  have apart (b' : List Nat) (w : List Nat) (hw : db.decomposition form.isCompatible (s :: b') = x :: w)
      (hstop : ∀ out l between, db.isStarter l = true → (∀ w, db.compose (db.decomposition form.isCompatible a ++ w) = out ++ db.composeAfter l between w) → db.isBlocked between x = true ∨ db.composite? l x = none) :
      db.normalize form (a ++ s :: b') = db.normalize form a ++ db.normalize form (s :: b') := by
    rw [as, as, as, (part b').1, hw]
    rcases compose_state hq (db.decomposition form.isCompatible a) with hm | ⟨out, l, between, h1, _, h3⟩
    · have e := compose_marks hm []
      rw [List.append_nil] at e
      rw [compose_marks hm, e]; simp [compose]
    · have e := h3 []
      rw [List.append_nil] at e
      rw [h3, e, composeAfter, composeAfter, compose, hx1]
      rcases hstop out l between h1 h3 with hb | hc
      · rw [hb]; simp
      · rw [hc]; cases db.isBlocked between x <;> simp
  have hstop : ∀ out l between, db.isStarter l = true → (∀ w, db.compose (db.decomposition form.isCompatible a ++ w) = out ++ db.composeAfter l between w) →
      db.isBlocked between x = true ∨ db.composite? l x = none := by
    intro out l between h1 h3
    cases hb : db.isBlocked between x with
    | true => exact .inl rfl
    | false =>
      refine .inr ?_
      cases hp : db.composite? l x with
      | none => rfl
      | some p =>
        exfalso
        have h0 := isBlocked_starter hx1 hb
        subst h0
        obtain ⟨q, tail, he, hle⟩ := composeAfter_first hz form.isCompatible (db.order (xs ++ b.flatMap (db.decompose form.isCompatible))) p []
        have h4 : a ++ s :: b = out ++ q :: tail := by
          rw [← hn, as, (part b).1, (part b).2, h3, composeAfter, hb, hp]; dsimp only; rw [he]
        have h5 : db.normalize form a = out ++ [l] := by
          have := h3 []
          rw [List.append_nil] at this
          rw [as, this, composeAfter]; rfl
        have h6 : (a.flatMap (db.decompose form.isCompatible)).length = (out.flatMap (db.decompose form.isCompatible)).length + (db.decompose form.isCompatible l).length := by
          have := congrArg List.length (hz.decomposition_normalize form.isCompatible form a)
          rw [Bool.or_self, h5, length_decomposition, length_decomposition] at this
          rw [← this]; simp
        have h7 := hz.decompose_composite form.isCompatible hp
        rw [hx1 |> fun _ => h7, List.length_append] at hle
        have h8 := one_le_decompose hz form.isCompatible x
        have h9 := one_le_decompose hz form.isCompatible l
        rcases List.append_eq_append_iff.1 h4 with ⟨y, hy, _⟩ | ⟨y, hy, hz'⟩
        · rw [hy] at h6; simp at h6; omega
        · cases y with
          | nil => rw [hy, List.append_nil] at h6; omega
          | cons y0 y =>
            have := (List.cons.inj hz').1
            subst this
            rw [hy] at h6; simp at h6; omega
  have both := apart b _ (part b).2 hstop
  exact ⟨hz.of_append (both.symm.trans hn), fun b' => apart b' _ (part b').2 hstop⟩

/-! ## A mark behind a part -/

/-- Where the ordering puts a character that comes last: what follows it then is reorderable with it. -/
theorem order_last (db : Database) (c : Nat) (text : List Nat) : ∃ u v, db.order text = u ++ v ∧ db.order (text ++ [c]) = u ++ c :: v ∧ ∀ d ∈ v, db.isReorderable d c = true := by
  induction text with
  | nil => exact ⟨[], [], rfl, rfl, by simp⟩
  | cons a text ih =>
    obtain ⟨u, v, h1, h2, h3⟩ := ih
    rw [order, List.cons_append, order, h1, h2]
    clear h1 h2
    induction u with
    | nil =>
      cases hac : db.isReorderable a c with
      | true => exact ⟨[], db.insert a v, rfl, by simp [insert, hac], fun d hd => (db.mem_insert.1 hd).elim (fun e => e ▸ hac) (h3 d)⟩
      | false =>
        refine ⟨[a], v, ?_, by simp [insert, hac], h3⟩
        cases v with
        | nil => rfl
        | cons d v =>
          have hd := db.isReorderable_iff.1 (h3 d (by simp))
          have : db.isReorderable a d = false := by
            rw [Bool.eq_false_iff]; intro h
            have h := db.isReorderable_iff.1 h
            rw [Bool.eq_false_iff] at hac
            exact hac (db.isReorderable_iff.2 ⟨hd.1, by omega⟩)
          simp [insert, this]
    | cons b u ih =>
      cases hab : db.isReorderable a b with
      | true =>
        obtain ⟨u', v', e1, e2, e3⟩ := ih
        refine ⟨b :: u', v', ?_, ?_, e3⟩
        · rw [List.cons_append, insert, hab]; dsimp only; rw [e1]; rfl
        · rw [List.cons_append, insert, hab]; dsimp only; rw [e2]; rfl
      | false => exact ⟨a :: b :: u, v, by simp [insert, hab], by simp [insert, hab], h3⟩

theorem isStarter_false_of_reorderable {d c : Nat} (h : db.isReorderable d c = true) : db.isStarter d = false := by
  rw [Bool.eq_false_iff]; intro hs
  have h := db.isReorderable_iff.1 h
  have := Nat.eq_of_beq_eq_true hs
  omega

/-- A mark that was passed changes nothing for those of higher classes behind it. -/
theorem composeAfter_passed (h : db.IsQuick) {c : Nat} (hc : db.isStarter c = false) {v : List Nat} (hv : ∀ d ∈ v, db.isReorderable d c = true) {l : Nat} (hl : db.isStarter l = true)
    (near far : List Nat) : ∃ q v', db.isStarter q = true ∧ (∀ d ∈ v', d ∈ v) ∧ db.composeAfter l (near ++ c :: far) v = q :: (far.reverse ++ c :: (near.reverse ++ v')) ∧
      db.composeAfter l (near ++ far) v = q :: (far.reverse ++ (near.reverse ++ v')) := by
  induction v generalizing l near with
  | nil => exact ⟨l, [], hl, by simp, by rw [composeAfter]; simp, by rw [composeAfter]; simp⟩
  | cons d v ih =>
    have hd := db.isReorderable_iff.1 (hv d (by simp))
    have hv := fun e he => hv e (List.mem_cons_of_mem d he)
    have hsd : db.isStarter d = false := isStarter_false_of_reorderable (db.isReorderable_iff.2 hd)
    have hb : db.isBlocked (near ++ c :: far) d = db.isBlocked (near ++ far) d := by
      have : Nat.ble (db.canonicalCombiningClass d) (db.canonicalCombiningClass c) = false := by
        rw [Bool.eq_false_iff]; intro hb; have := Nat.ble_eq.mp hb; omega
      simp [isBlocked, List.any_append, hc, this]
    rw [composeAfter, composeAfter, hb, hsd]
    split
    · next p _ hp =>
      obtain ⟨q, v', h1, h2, h3, h4⟩ := ih hv (h.ofParts hp).2 near
      exact ⟨q, v', h1, fun e he => List.mem_cons_of_mem d (h2 e he), h3, h4⟩
    · obtain ⟨q, v', h1, h2, h3, h4⟩ := ih hv hl (d :: near)
      refine ⟨q, d :: v', h1, fun e he => ?_, ?_, ?_⟩
      rotate_left
      · rw [List.cons_append] at h3; rw [h3]; simp
      · rw [List.cons_append] at h4; rw [h4]; simp
      rcases List.mem_cons.1 he with rfl | he
      · simp
      · exact List.mem_cons_of_mem d (h2 e he)

theorem mark_apart (h : db ∈ editions) {form : Form} (hf : form.isComposed = true) {a : List Nat} {c : Nat} (hc : db.isStarter c = false) (hn : db.normalize form (a ++ [c]) = a ++ [c]) :
    db.normalize form a = a := by
  have hq := editions_are_quick h
  have hdc := decompose_mark h (form := form) (quickCheckOf_of_mem h (text := a ++ [c]) (by rw [hn]; simp)) hc
  obtain ⟨u, v, h1, h2, h3⟩ := order_last db c (a.flatMap (db.decompose form.isCompatible))
  have as (t : List Nat) : db.normalize form t = db.compose (db.order (t.flatMap (db.decompose form.isCompatible))) := by rw [normalize, hf]; rfl
  have hself : db.isReorderable c c = false := by rw [Bool.eq_false_iff]; intro h; have := (db.isReorderable_iff.1 h).2; omega
  have hv : ∀ d ∈ v, db.isStarter d = false := fun d hd => isStarter_false_of_reorderable (h3 d hd)
  have hnv : c ∉ v := fun hm => by rw [h3 c hm] at hself; cases hself
  rw [as, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hdc, h2] at hn
  rw [as, h1]
  rcases compose_state hq u with hu | ⟨out, l, between, hl, _, hs⟩
  · have e1 := compose_marks (marks := u ++ c :: v) (fun d hd => by
      simp only [List.mem_append, List.mem_cons] at hd
      rcases hd with hd | rfl | hd
      · exact hu d hd
      · exact hc
      · exact hv d hd) []
    have e2 := compose_marks (marks := u ++ v) (fun d hd => (List.mem_append.1 hd).elim (hu d) (hv d)) []
    rw [List.append_nil] at e1 e2
    rw [e1, compose, List.append_nil] at hn
    rw [e2, compose, List.append_nil]
    cases v with
    | nil => rw [List.append_nil]; exact List.append_cancel_right hn
    | cons d v =>
      have := congrArg List.getLast? hn
      rw [List.getLast?_concat, List.getLast?_append, List.getLast?_cons_cons] at this
      exact absurd (List.mem_of_getLast? (by simpa using this)) hnv
  · rw [hs, composeAfter] at hn
    rw [hs]
    have last {q : Nat} {before after : List Nat} (hq : db.isStarter q = true) (ha : c ∉ after) (hb : c ∉ before) (he : out ++ q :: (before.reverse ++ after) = a ++ [c]) : False := by
      have := congrArg List.getLast? he
      rw [List.getLast?_concat, List.getLast?_append] at this
      have hm : c ∈ q :: (before.reverse ++ after) := by
        cases hg : (q :: (before.reverse ++ after)).getLast? with
        | none => simp at hg
        | some z => rw [hg] at this; simp at this; exact this ▸ List.mem_of_getLast? hg
      simp only [List.mem_cons, List.mem_append, List.mem_reverse] at hm
      rcases hm with rfl | hm | hm
      · rw [hc] at hq; cases hq
      · exact hb hm
      · exact ha hm
    split at hn
    · next p hb hp =>
      exfalso
      obtain ⟨q, v', h4, h5, _, h6⟩ := composeAfter_passed hq hc h3 (hq.ofParts hp).2 [] between
      rw [show db.composeAfter p between v = _ from h6] at hn
      refine last h4 (fun hm => hnv (h5 c hm)) (fun hm => ?_) hn
      have := (List.any_eq_false.1 hb c hm)
      simp at this
    · rw [hc] at hn
      dsimp only at hn
      obtain ⟨q, v', _, h5, h6, h7⟩ := composeAfter_passed hq hc h3 hl [] between
      rw [show db.composeAfter l (c :: between) v = _ from h6] at hn
      rw [show db.composeAfter l between v = _ from h7]
      have e : out ++ q :: (between.reverse ++ c :: v') = (out ++ q :: between.reverse) ++ c :: v' := by simp
      simp only [List.reverse_nil, List.nil_append] at hn ⊢
      rw [e] at hn
      cases hv' : v' with
      | nil => subst hv'; simpa using List.append_cancel_right hn
      | cons d w =>
        have := congrArg List.getLast? hn
        rw [List.getLast?_concat, List.getLast?_append, hv', List.getLast?_cons_cons] at this
        exact absurd (h5 c (hv' ▸ List.mem_of_getLast? (by simpa using this))) hnv

/-! ## Every part -/

/-- Characters without mappings in canonical order are their own decomposition. -/
theorem normalize_of_plain {form : Form} (hf : form.isComposed = false) {text : List Nat} (hm : ∀ c ∈ text, db.mapping? form.isCompatible c = none) (ho : db.IsOrdered text) :
    db.normalize form text = text := by
  rw [normalize, hf]; exact decomposition_of_isFull hm (db.order_of_isOrdered ho)

theorem isNormalized_before (h : db ∈ editions) {form : Form} {a b : List Nat} (hn : db.isNormalized form (a ++ b) = true) : db.isNormalized form a = true := by
  have ho := isOrdered_normalize h form (a ++ b)
  rw [isNormalized, beq_iff_eq] at hn ⊢
  cases hf : form.isComposed with
  | false =>
    have hm := (editions_are_normalizing h).isFull_decomposition (isCompatible := form.isCompatible) (text := a ++ b)
    rw [hn] at ho
    have hd : db.decomposition form.isCompatible (a ++ b) = a ++ b := by rw [normalize, hf] at hn; exact hn
    rw [hd] at hm
    exact normalize_of_plain hf (fun c hc => hm c (by simp [hc])) (isOrdered_left ho)
  | true =>
    clear ho
    generalize hr : b.reverse = r
    induction r generalizing b with
    | nil => rw [List.reverse_eq_nil_iff.1 hr, List.append_nil] at hn; exact hn
    | cons c r ih =>
      have hb : b = r.reverse ++ [c] := by rw [← List.reverse_reverse b, hr, List.reverse_cons]
      rw [hb, ← List.append_assoc] at hn
      refine ih (b := r.reverse) ?_ (List.reverse_reverse r)
      cases hc : db.isStarter c with
      | true => exact (starter_apart h hf (b := []) hc hn).1.1
      | false => exact mark_apart h hf hc hn

theorem isNormalized_behind (h : db ∈ editions) {form : Form} {a b : List Nat} (hn : db.isNormalized form (a ++ b) = true) : db.isNormalized form b = true := by
  have ho := isOrdered_normalize h form (a ++ b)
  rw [isNormalized, beq_iff_eq] at hn ⊢
  rw [hn] at ho
  cases hf : form.isComposed with
  | false =>
    have hm := (editions_are_normalizing h).isFull_decomposition (isCompatible := form.isCompatible) (text := a ++ b)
    have hd : db.decomposition form.isCompatible (a ++ b) = a ++ b := by rw [normalize, hf] at hn; exact hn
    rw [hd] at hm
    exact normalize_of_plain hf (fun c hc => hm c (by simp [hc])) (isOrdered_right ho)
  | true =>
    have hb := isOrdered_right ho
    have hno : ∀ c ∈ b, db.quickCheckOf form c ≠ .No := fun c hc => quickCheckOf_of_mem h (text := a ++ b) (by rw [hn]; simp [hc])
    obtain ⟨marks, rest, rfl, hs, hr⟩ := db.marks_and_rest b
    have hmarks : marks.flatMap (db.decompose form.isCompatible) = marks := by
      have : marks.flatMap (db.decompose form.isCompatible) = marks.flatMap fun c => [c] := flatMap_congr fun c hc => decompose_mark h (hno c (by simp [hc])) (hs c hc)
      rw [this]; simp
    have hrest : db.normalize form rest = rest := by
      cases rest with
      | nil => cases form <;> rfl
      | cons s rest => rw [← List.append_assoc] at hn; exact (starter_apart h hf hr hn).1.2
    have hbegin : Begins (db.isStarter · = true) (rest.flatMap (db.decompose form.isCompatible)) := by
      cases rest with
      | nil => trivial
      | cons s rest =>
        obtain ⟨x, xs, hx, hx1⟩ := decompose_starter h (hno s (by simp)) hr
        rw [List.flatMap_cons, hx]; exact hx1
    rw [normalize, hf] at hrest ⊢
    dsimp only at hrest ⊢
    rw [decomposition, List.flatMap_append, hmarks, order_append' hbegin, db.order_of_isOrdered (isOrdered_left hb), compose_marks hs]
    exact congrArg (marks ++ ·) hrest

/-- spec 061 FR20: UAX #15 §1.4/prose-3: from any offset of a text in a form up to any other one the text is in that form. [UAX #15: 1.4/prose-3/1, 2] -/
theorem isNormalized_part (h : db ∈ editions) {form : Form} {text : List Nat} (hn : db.isNormalized form text = true) (from' count : Nat) :
    db.isNormalized form ((text.drop from').take count) = true := by
  have h1 : db.isNormalized form (text.drop from') = true := isNormalized_behind h (a := text.take from') (by rw [List.take_append_drop]; exact hn)
  exact isNormalized_before h (b := (text.drop from').drop count) (by rw [List.take_append_drop]; exact h1)

end Unicode.Database
