import Unicode.Normalization.QuickCheckData

/-!
# Texts one after the other (UAX #15 §1.4, §9.1)

Two texts in a form, one after the other, need not be in that form. `concatenate` normalizes only the part around the place where
they meet, and `concatenate_eq` says that it gives what the normalization of both together gives. -/

namespace Unicode.Database

variable {db : Database}

theorem compose_append {y : Nat} (hs : db.isStarter y = true) (hi : db.IsInert y) (before rest : List Nat) :
    db.compose (before ++ y :: rest) = db.compose before ++ db.compose (y :: rest) := by
  have hy : db.compose (y :: rest) = db.composeAfter y [] rest := by rw [compose, hs]
  have after (l : Nat) (between before : List Nat) : db.composeAfter l between (before ++ y :: rest) =
      db.composeAfter l between before ++ db.compose (y :: rest) := by
    induction before generalizing l between with
    | nil => rw [List.nil_append, composeAfter_starter hs hi, composeAfter, hy]; rfl
    | cons c before ih =>
      rw [List.cons_append, composeAfter, composeAfter]
      split
      · exact ih ..
      · split
        · rw [ih]; simp
        · exact ih ..
  induction before with
  | nil => rfl
  | cons c before ih =>
    rw [List.cons_append, compose, compose]
    split
    · exact after ..
    · rw [ih]; rfl

/-- What a text is normalized to, where a boundary parts it: each part by itself. -/
theorem IsQuick.normalize_append (h : db.IsQuick) {form : Form} {c : Nat} (hc : db.isBoundary form c = true)
    (before rest : List Nat) :
    db.normalize form (before ++ c :: rest) = db.normalize form before ++ db.normalize form (c :: rest) := by
  simp only [isBoundary, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hs, hq⟩ := hc
  obtain ⟨y, ys, hy, hys, hi⟩ : ∃ y ys, db.decompose form.isCompatible c = y :: ys ∧ db.isStarter y = true ∧
      (form.isComposed = true → db.IsInert y) := by
    cases hf : form.isComposed with
    | false =>
      refine ⟨c, [], decompose_of_none ?_, hs, nofun⟩
      cases hm : db.mapping? form.isCompatible c with
      | none => rfl
      | some text => rw [(h.ofYes hm hq).1] at hf; cases hf
    | true =>
      obtain ⟨y, ys, h1, h2, h3, _⟩ := h.composeAfter_decompose _ (Nat.le_refl _) hq hs
      exact ⟨y, ys, h1, h2, fun _ => h.isInert hf h3⟩
  have hd : db.decomposition form.isCompatible (before ++ c :: rest) =
      db.decomposition form.isCompatible before ++ db.decomposition form.isCompatible (c :: rest) := by
    rw [decomposition, List.flatMap_append, order_append']
    · rfl
    · rw [List.flatMap_cons, hy]; exact hys
  unfold normalize
  rw [hd]
  split
  · rfl
  · next hf =>
    have hr : db.decomposition form.isCompatible (c :: rest) = y :: db.order (ys ++
        rest.flatMap (db.decompose form.isCompatible)) := by
      rw [decomposition, List.flatMap_cons, hy, List.cons_append, order_starter hys]
    rw [hr, compose_append hys (hi hf)]

/-! ## Parts of a normalized text -/

theorem length_insert (a : Nat) (rest : List Nat) : (db.insert a rest).length = rest.length + 1 := by
  induction rest with
  | nil => rfl
  | cons b rest ih => rw [insert]; split <;> simp [ih]

theorem length_order (text : List Nat) : (db.order text).length = text.length := by
  induction text with
  | nil => rfl
  | cons a rest ih => rw [order, length_insert, ih]; rfl

theorem length_decomposition_append (k : Bool) (a b : List Nat) : (db.decomposition k (a ++ b)).length =
    (db.decomposition k a).length + (db.decomposition k b).length := by
  simp only [decomposition, length_order, List.flatMap_append, List.length_append]

theorem IsNormalizing.length_le (h : db.IsNormalizing) (k : Bool) (text : List Nat) :
    text.length ≤ (db.decomposition k text).length := by
  have one (c : Nat) : 1 ≤ (db.decompose k c).length := by
    show 1 ≤ (db.decomposeWith k depths c).length
    generalize depths = depth
    induction depth generalizing c with
    | zero => exact Nat.le_refl _
    | succ depth ih =>
      rw [decomposeWith]
      cases hm : db.mapping? k c with
      | none => exact Nat.le_refl _
      | some text =>
        cases text with
        | nil => exact absurd rfl (h.ofMapping hm)
        | cons d text => dsimp only; rw [List.flatMap_cons, List.length_append]; have := ih d; omega
  rw [decomposition, length_order]
  induction text with
  | nil => exact Nat.le_refl _
  | cons c text ih => rw [List.flatMap_cons, List.length_append, List.length_cons]; have := one c; omega

/-- Two parts whose normalizations make up the same text are normalized: a longer one would have a longer decomposition. -/
theorem IsNormalizing.of_append (h : db.IsNormalizing) {form : Form} {a b : List Nat}
    (he : db.normalize form a ++ db.normalize form b = a ++ b) : db.normalize form a = a ∧ db.normalize form b = b := by
  have same (text : List Nat) : (db.decomposition form.isCompatible (db.normalize form text)).length =
      (db.decomposition form.isCompatible text).length := by
    rw [h.decomposition_normalize, Bool.or_self]
  rcases List.append_eq_append_iff.1 he with ⟨x, hx, hy⟩ | ⟨x, hx, hy⟩
  · have h1 := same b
    rw [hy, length_decomposition_append] at h1
    have := h.length_le form.isCompatible x
    have : x = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; exact ⟨by simpa using hx.symm, by simpa using hy⟩
  · have h1 := same a
    rw [hx, length_decomposition_append] at h1
    have := h.length_le form.isCompatible x
    have : x = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; exact ⟨by simpa using hx, by simpa using hy.symm⟩

theorem splitLast_spec (p : Nat → Bool) (text : List Nat) : (splitLast p text).1 ++ (splitLast p text).2 = text ∧
    ((splitLast p text).1 = [] ∨ ∃ c rest, (splitLast p text).2 = c :: rest ∧ p c = true) := by
  have h := List.takeWhile_append_dropWhile (p := (!p ·)) (l := text.reverse)
  unfold splitLast
  split
  · exact ⟨rfl, .inl rfl⟩
  · next c before hd =>
    rw [hd] at h
    refine ⟨by have := congrArg List.reverse h; simpa using this, .inr ⟨c, _, rfl, ?_⟩⟩
    have := List.head?_dropWhile_not (!p ·) text.reverse
    rw [hd] at this
    simpa using this

/-- What is computed at the place where two normalized texts meet is what the normalization of both together gives, when the code points at which they are parted are boundaries. -/
theorem IsQuick.concatenateAt_eq (h : db.IsQuick) {form : Form} {p : Nat → Bool} (hp : ∀ c, p c = true → db.isBoundary form c = true) {a b : List Nat}
    (ha : db.normalize form a = a) (hb : db.normalize form b = b) : db.concatenateAt form p a b = db.normalize form (a ++ b) := by
  -- Where a text is parted before a boundary, its normalization is parted, and what is normalized stays so.
  have part (x y : List Nat) (hy : x = [] ∨ y = [] ∨ ∃ c rest, y = c :: rest ∧ p c = true) :
      db.normalize form (x ++ y) = db.normalize form x ++ db.normalize form y := by
    have hn : db.normalize form [] = [] := by cases form <;> rfl
    rcases hy with rfl | rfl | ⟨c, rest, rfl, hc⟩
    · rw [hn]; rfl
    · rw [hn, List.append_nil, List.append_nil]
    · exact h.normalize_append (hp c hc) x rest
  obtain ⟨h1, h2⟩ := splitLast_spec p a
  have h3 := List.takeWhile_append_dropWhile (p := (!p ·)) (l := b)
  unfold concatenateAt
  dsimp only
  generalize (splitLast p a).1 = before at h1 h2 ⊢
  generalize (splitLast p a).2 = last at h1 h2 ⊢
  have h4 : b.dropWhile (!p ·) = [] ∨ ∃ c rest, b.dropWhile (!p ·) = c :: rest ∧ p c = true := by
    have := List.head?_dropWhile_not (!p ·) b
    cases hd : b.dropWhile (!p ·) with
    | nil => exact .inl rfl
    | cons c rest => rw [hd] at this; exact .inr ⟨c, rest, rfl, by simpa using this⟩
  generalize b.takeWhile (!p ·) = first at h3 ⊢
  generalize b.dropWhile (!p ·) = after at h3 h4 ⊢
  subst h1 h3
  have hl : before = [] ∨ last ++ (first ++ after) = [] ∨
      ∃ c rest, last ++ (first ++ after) = c :: rest ∧ p c = true := by
    rcases h2 with h2 | ⟨c, rest, rfl, hc⟩
    · exact .inl h2
    · exact .inr (.inr ⟨c, _, rfl, hc⟩)
  have h5 := (h.normal.of_append ((part before last (h2.imp id .inr)).symm.trans ha)).1
  have h6 := (h.normal.of_append ((part first after (.inr h4)).symm.trans hb)).2
  rw [List.append_assoc, part _ _ hl, h5, ← List.append_assoc last, part _ _ (.inr h4), h6]

/-- spec 061 FR2: UAX #15 §1.4/prose-2 and §9.1/prose-11: two texts in a form, parted at code points with the class 0 and the value Yes, are what the normalization of both together gives. [UAX #15: 1.4/prose-2/1; 9.1/prose-11/1] -/
theorem concatenate_eq {db : Database} (h : db ∈ editions) {form : Form} {a b : List Nat} (ha : db.isNormalized form a = true)
    (hb : db.isNormalized form b = true) : db.concatenate form a b = db.normalize form (a ++ b) :=
  (editions_are_quick h).concatenateAt_eq (fun _ => id) (beq_iff_eq.1 ha) (beq_iff_eq.1 hb)

end Unicode.Database
