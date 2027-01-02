import Unicode.Encoding.Schemes

/-!
# What encoding forms do with every text (chapter 3, §3.9)

`decodes_iff`: a code unit sequence is decoded to a text exactly when it is the one that the text is encoded to. So each text has one sequence and each well-formed sequence one text (§3.9/prose-14), and the ranges of table 3-7, unit by unit, say the same as the bits of table 3-6. And whatever is decoded, with U+FFFD for what is ill-formed, has only
scalar values.
-/

namespace Unicode

theorem ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]

theorem blt_eq_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]

/-- D76, as §3.9/prose-3 has it. [Unicode Standard: 3.9/prose-3] -/
theorem isScalarValue_iff {c : Nat} : isScalarValue c = true ↔ c < 0xD800 ∨ (0xE000 ≤ c ∧ c < 0x110000) := by
  simp only [isScalarValue, isHighSurrogate, isLowSurrogate, codePoints, ble_eq_decide, blt_eq_decide, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_iff, decide_eq_false_iff_not]
  omega

namespace EncodingForm

/-! ## The first unit, by table 3-7 and D91 -/

theorem first_one {u : Nat} (h : u ≤ 0x7F) : first utf8 u = some (.whole u) := by unfold first; exact ite_eq_left h

theorem first_two {u : Nat} (h1 : 0xC2 ≤ u) (h2 : u ≤ 0xDF) : first utf8 u = some (.part (u - 0xC0) 0x80 0xBF 0x80 0x40 0) := by
  unfold first; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

theorem first_E0 : first utf8 0xE0 = some (.part 0 0xA0 0xBF 0x80 0x40 1) := by decide

theorem first_ED : first utf8 0xED = some (.part 0xD 0x80 0x9F 0x80 0x40 1) := by decide

theorem first_three {u : Nat} (h1 : 0xE1 ≤ u) (h2 : u ≤ 0xEF) (h : u ≠ 0xED) : first utf8 u = some (.part (u - 0xE0) 0x80 0xBF 0x80 0x40 1) := by
  unfold first; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h, ite_eq_left h2]

theorem first_F0 : first utf8 0xF0 = some (.part 0 0x90 0xBF 0x80 0x40 2) := by decide

theorem first_F4 : first utf8 0xF4 = some (.part 4 0x80 0x8F 0x80 0x40 2) := by decide

theorem first_four {u : Nat} (h1 : 0xF1 ≤ u) (h2 : u ≤ 0xF3) : first utf8 u = some (.part (u - 0xF0) 0x80 0xBF 0x80 0x40 2) := by
  unfold first; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

theorem first_high {u : Nat} (h1 : 0xD800 ≤ u) (h2 : u ≤ 0xDBFF) : first utf16 u = some (.part (0x40 + (u - 0xD800)) 0xDC00 0xDFFF 0xDC00 0x400 0) := by
  unfold first; simp [isHighSurrogate, h1, h2]

theorem isHighSurrogate_iff {u : Nat} : isHighSurrogate u = true ↔ 0xD800 ≤ u ∧ u ≤ 0xDBFF := by
  rw [isHighSurrogate, ble_eq_decide, ble_eq_decide, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]

theorem isLowOrBeyond_iff {u : Nat} : (isLowSurrogate u || Nat.ble 0x10000 u) = true ↔ (0xDC00 ≤ u ∧ u ≤ 0xDFFF) ∨ 0x10000 ≤ u := by
  rw [isLowSurrogate, ble_eq_decide, ble_eq_decide, ble_eq_decide, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]

theorem first_alone {u : Nat} (h1 : u < 0x10000) (h2 : isScalarValue u = true) : first utf16 u = some (.whole u) := by
  rw [isScalarValue_iff] at h2
  unfold first
  dsimp only
  rw [ite_eq_right (by rw [isHighSurrogate_iff]; omega), ite_eq_right (by rw [isLowOrBeyond_iff]; omega)]

/-! ## Further units -/

/-- What `follow` does with a unit that ends a sequence, and with one that goes on. -/
theorem follow_last {form : EncodingForm} {found low high base factor count u : Nat} {rest : List Nat} (h1 : low ≤ u) (h2 : u ≤ high) :
    form.follow (some (.part found low high base factor 0)) count (u :: rest) = (some (.whole (found * factor + (u - base))), count + 1) := by
  rw [follow, step, Begun.next, ite_eq_left (by simp [h1, h2])]

theorem follow_more {form : EncodingForm} {found low high base factor count more u : Nat} {rest : List Nat} (h1 : low ≤ u) (h2 : u ≤ high) :
    form.follow (some (.part found low high base factor (more + 1))) count (u :: rest) =
      form.follow (some (.part (found * factor + (u - base)) 0x80 0xBF 0x80 0x40 more)) (count + 1) rest := by
  rw [follow, step, Begun.next, ite_eq_left (by simp [h1, h2])]

theorem follow_first {form : EncodingForm} {u : Nat} {rest : List Nat} {found low high base factor more : Nat} (h : form.first u = some (.part found low high base factor more)) :
    form.follow none 0 (u :: rest) = form.follow (some (.part found low high base factor more)) 1 rest := by
  rw [follow, step, h]

theorem follow_whole {form : EncodingForm} {u c : Nat} {rest : List Nat} (h : form.first u = some (.whole c)) : form.follow none 0 (u :: rest) = (some (.whole c), 1) := by
  rw [follow, step, h]

/-- A part goes on with a unit of its range only. -/
theorem of_follow_unit {form : EncodingForm} {found low high base factor more count c n : Nat} {units : List Nat}
    (h : form.follow (some (.part found low high base factor more)) count units = (some (.whole c), n)) : ∃ u rest, units = u :: rest ∧ low ≤ u ∧ u ≤ high := by
  cases units with
  | nil => rw [follow] at h; cases h
  | cons u rest =>
    by_cases hr : low ≤ u ∧ u ≤ high
    · exact ⟨u, rest, rfl, hr.1, hr.2⟩
    · have hn : Begun.next u (.part found low high base factor more) = none := by
        rw [Begun.next.eq_def]
        exact ite_eq_right (by simpa only [ble_eq_decide, Bool.and_eq_true, decide_eq_true_iff] using hr)
      rw [follow, step, hn] at h; cases h

/-- What was whole behind the last unit. -/
theorem of_follow_last {form : EncodingForm} {found low high base factor count c n : Nat} {units : List Nat} (h : form.follow (some (.part found low high base factor 0)) count units = (some (.whole c), n)) :
    ∃ u rest, units = u :: rest ∧ low ≤ u ∧ u ≤ high ∧ c = found * factor + (u - base) ∧ n = count + 1 := by
  obtain ⟨u, rest, rfl, h1, h2⟩ := of_follow_unit h
  rw [follow_last h1 h2, Prod.mk.injEq, Option.some.injEq, Begun.whole.injEq] at h
  exact ⟨u, rest, rfl, h1, h2, h.1.symm, h.2.symm⟩

/-- What was whole behind one unit and more. -/
theorem of_follow_more {form : EncodingForm} {found low high base factor more count c n : Nat} {units : List Nat}
    (h : form.follow (some (.part found low high base factor (more + 1))) count units = (some (.whole c), n)) : ∃ u rest, units = u :: rest ∧ low ≤ u ∧ u ≤ high ∧
      form.follow (some (.part (found * factor + (u - base)) 0x80 0xBF 0x80 0x40 more)) (count + 1) rest = (some (.whole c), n) := by
  obtain ⟨u, rest, rfl, h1, h2⟩ := of_follow_unit h
  rw [follow_more h1 h2] at h
  exact ⟨u, rest, rfl, h1, h2, h⟩

/-! ## One scalar value -/

theorem encodeValue_ne_nil (form : EncodingForm) (c : Nat) : form.encodeValue c ≠ [] := by
  unfold encodeValue; cases form <;> dsimp only <;> repeat' split
  all_goals simp

/-- The units of a scalar value are followed to that value, whatever comes behind them. -/
theorem follow_encodeValue (form : EncodingForm) {c : Nat} (hc : isScalarValue c = true) (rest : List Nat) :
    form.follow none 0 (form.encodeValue c ++ rest) = (some (.whole c), (form.encodeValue c).length) := by
  have hv := isScalarValue_iff.1 hc
  cases form with
  | utf32 => exact follow_whole (by unfold first; exact ite_eq_left hc)
  | utf16 =>
    unfold encodeValue; dsimp only
    split
    · next h => exact follow_whole (first_alone h hc)
    · next h =>
      simp only [List.cons_append, List.nil_append]
      rw [follow_first (first_high (by omega) (by omega)), follow_last (by omega) (by omega)]
      simp only [List.length_cons, List.length_nil, Prod.mk.injEq, Option.some.injEq, Begun.whole.injEq, and_true]; omega
  | utf8 =>
    unfold encodeValue; dsimp only
    split
    · exact follow_whole (first_one (by omega))
    split
    · simp only [List.cons_append, List.nil_append]
      rw [follow_first (first_two (by omega) (by omega)), follow_last (by omega) (by omega)]
      simp only [List.length_cons, List.length_nil, Prod.mk.injEq, Option.some.injEq, Begun.whole.injEq, and_true]; omega
    split
    · simp only [List.cons_append, List.nil_append]
      by_cases h0 : c / 0x1000 = 0
      · rw [h0, follow_first first_E0, follow_more (by omega) (by omega), follow_last (by omega) (by omega)]
        simp only [List.length_cons, List.length_nil, Prod.mk.injEq, Option.some.injEq, Begun.whole.injEq, and_true]; omega
      by_cases hd : c / 0x1000 = 0xD
      · rw [hd, follow_first first_ED, follow_more (by omega) (by omega), follow_last (by omega) (by omega)]
        simp only [List.length_cons, List.length_nil, Prod.mk.injEq, Option.some.injEq, Begun.whole.injEq, and_true]; omega
      · rw [follow_first (first_three (by omega) (by omega) (by omega)), follow_more (by omega) (by omega), follow_last (by omega) (by omega)]
        simp only [List.length_cons, List.length_nil, Prod.mk.injEq, Option.some.injEq, Begun.whole.injEq, and_true]; omega
    · simp only [List.cons_append, List.nil_append]
      by_cases h0 : c / 0x40000 = 0
      · rw [h0, follow_first first_F0, follow_more (by omega) (by omega), follow_more (by omega) (by omega), follow_last (by omega) (by omega)]
        simp only [List.length_cons, List.length_nil, Prod.mk.injEq, Option.some.injEq, Begun.whole.injEq, and_true]; omega
      by_cases h4 : c / 0x40000 = 4
      · rw [h4, follow_first first_F4, follow_more (by omega) (by omega), follow_more (by omega) (by omega), follow_last (by omega) (by omega)]
        simp only [List.length_cons, List.length_nil, Prod.mk.injEq, Option.some.injEq, Begun.whole.injEq, and_true]; omega
      · rw [follow_first (first_four (by omega) (by omega)), follow_more (by omega) (by omega), follow_more (by omega) (by omega), follow_last (by omega) (by omega)]
        simp only [List.length_cons, List.length_nil, Prod.mk.injEq, Option.some.injEq, Begun.whole.injEq, and_true]; omega

/-- And only those: what is followed to a value begins with its units. -/
theorem of_follow {form : EncodingForm} {units : List Nat} {c n : Nat} (h : form.follow none 0 units = (some (.whole c), n)) :
    isScalarValue c = true ∧ n = (form.encodeValue c).length ∧ ∃ rest, units = form.encodeValue c ++ rest := by
  cases units with
  | nil => rw [follow] at h; cases h
  | cons u rest =>
    cases form with
    | utf32 =>
      by_cases hu : isScalarValue u = true
      · rw [follow_whole (by unfold first; exact ite_eq_left hu)] at h; cases h; exact ⟨hu, rfl, rest, rfl⟩
      · rw [follow, step, first, ite_eq_right hu] at h; cases h
    | utf16 =>
      by_cases hh : 0xD800 ≤ u ∧ u ≤ 0xDBFF
      · rw [follow_first (first_high hh.1 hh.2)] at h
        obtain ⟨v, rest, hrv, h1, h2, hc, hn⟩ := of_follow_last h
        have hv : ¬(0x40 + (u - 0xD800)) * 0x400 + (v - 0xDC00) < 0x10000 := by omega
        refine ⟨isScalarValue_iff.2 (by omega), ?_, rest, ?_⟩ <;> unfold encodeValue <;> dsimp only <;> rw [hc, ite_eq_right hv]
        · rw [hn]; rfl
        · rw [hrv]; simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]; omega
      · by_cases hl : u < 0x10000 ∧ isScalarValue u = true
        · rw [follow_whole (first_alone hl.1 hl.2)] at h; cases h
          refine ⟨hl.2, ?_, rest, ?_⟩ <;> unfold encodeValue <;> dsimp only <;> rw [ite_eq_left hl.1] <;> rfl
        · rw [isScalarValue_iff] at hl
          have hn : first utf16 u = none := by
            unfold first
            dsimp only
            rw [ite_eq_right (by rw [isHighSurrogate_iff]; exact hh), ite_eq_left (by rw [isLowOrBeyond_iff]; omega)]
          rw [follow, step, hn] at h; cases h
    | utf8 =>
      -- One case for each row of table 3-7.
      by_cases h1 : u ≤ 0x7F
      · rw [follow_whole (first_one h1)] at h; cases h
        refine ⟨isScalarValue_iff.2 (by omega), ?_, rest, ?_⟩ <;> unfold encodeValue <;> dsimp only <;> rw [ite_eq_left (by omega)] <;> rfl
      by_cases h2 : u < 0xC2
      · have hn : first utf8 u = none := by unfold first; dsimp only; rw [ite_eq_right h1, ite_eq_left h2]
        rw [follow, step, hn] at h; cases h
      by_cases h3 : u ≤ 0xDF
      · rw [follow_first (first_two (by omega) h3)] at h
        obtain ⟨v, rest, hrv, l1, l2, hc, hn⟩ := of_follow_last h
        refine ⟨isScalarValue_iff.2 (by omega), ?_, rest, ?_⟩ <;> unfold encodeValue <;> dsimp only <;> rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [hn]; rfl
        · rw [hrv]; simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]; omega
      by_cases h4 : u ≤ 0xEF
      · have key : ∃ v w rest', rest = v :: w :: rest' ∧ 0x80 ≤ v ∧ v ≤ 0xBF ∧ 0x80 ≤ w ∧ w ≤ 0xBF ∧ (u = 0xE0 → 0xA0 ≤ v) ∧ (u = 0xED → v ≤ 0x9F) ∧ c = ((u - 0xE0) * 0x40 + (v - 0x80)) * 0x40 + (w - 0x80) ∧ n = 3 := by
          by_cases e0 : u = 0xE0
          · subst e0
            rw [follow_first first_E0] at h
            obtain ⟨v, restv, hrv, l1, l2, h⟩ := of_follow_more h
            obtain ⟨w, rest, hrw, k1, k2, hc, hn⟩ := of_follow_last h
            exact ⟨v, w, rest, by rw [hrv, hrw], by omega, l2, k1, k2, fun _ => l1, by omega, by omega, hn⟩
          by_cases ed : u = 0xED
          · subst ed
            rw [follow_first first_ED] at h
            obtain ⟨v, restv, hrv, l1, l2, h⟩ := of_follow_more h
            obtain ⟨w, rest, hrw, k1, k2, hc, hn⟩ := of_follow_last h
            exact ⟨v, w, rest, by rw [hrv, hrw], l1, by omega, k1, k2, by omega, fun _ => l2, by omega, hn⟩
          · rw [follow_first (first_three (by omega) h4 ed)] at h
            obtain ⟨v, restv, hrv, l1, l2, h⟩ := of_follow_more h
            obtain ⟨w, rest, hrw, k1, k2, hc, hn⟩ := of_follow_last h
            exact ⟨v, w, rest, by rw [hrv, hrw], l1, l2, k1, k2, fun h => absurd h e0, fun h => absurd h ed, by omega, hn⟩
        obtain ⟨v, w, rest, hr, l1, l2, k1, k2, e0, ed, hc, hn⟩ := key
        refine ⟨isScalarValue_iff.2 (by omega), ?_, rest, ?_⟩ <;> unfold encodeValue <;> dsimp only <;> rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [hn]; rfl
        · rw [hr]; simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]; omega
      by_cases h5 : u ≤ 0xF4
      · have key : ∃ v w x rest', rest = v :: w :: x :: rest' ∧ 0x80 ≤ v ∧ v ≤ 0xBF ∧ 0x80 ≤ w ∧ w ≤ 0xBF ∧ 0x80 ≤ x ∧ x ≤ 0xBF ∧ (u = 0xF0 → 0x90 ≤ v) ∧ (u = 0xF4 → v ≤ 0x8F) ∧
            c = (((u - 0xF0) * 0x40 + (v - 0x80)) * 0x40 + (w - 0x80)) * 0x40 + (x - 0x80) ∧ n = 4 := by
          by_cases f0 : u = 0xF0
          · subst f0
            rw [follow_first first_F0] at h
            obtain ⟨v, restv, hrv, l1, l2, h⟩ := of_follow_more h
            obtain ⟨w, restw, hrw, k1, k2, h⟩ := of_follow_more h
            obtain ⟨x, rest, hrx, j1, j2, hc, hn⟩ := of_follow_last h
            exact ⟨v, w, x, rest, by rw [hrv, hrw, hrx], by omega, l2, k1, k2, j1, j2, fun _ => l1, by omega, by omega, hn⟩
          by_cases f4 : u = 0xF4
          · subst f4
            rw [follow_first first_F4] at h
            obtain ⟨v, restv, hrv, l1, l2, h⟩ := of_follow_more h
            obtain ⟨w, restw, hrw, k1, k2, h⟩ := of_follow_more h
            obtain ⟨x, rest, hrx, j1, j2, hc, hn⟩ := of_follow_last h
            exact ⟨v, w, x, rest, by rw [hrv, hrw, hrx], l1, by omega, k1, k2, j1, j2, by omega, fun _ => l2, by omega, hn⟩
          · rw [follow_first (first_four (by omega) (by omega))] at h
            obtain ⟨v, restv, hrv, l1, l2, h⟩ := of_follow_more h
            obtain ⟨w, restw, hrw, k1, k2, h⟩ := of_follow_more h
            obtain ⟨x, rest, hrx, j1, j2, hc, hn⟩ := of_follow_last h
            exact ⟨v, w, x, rest, by rw [hrv, hrw, hrx], l1, l2, k1, k2, j1, j2, fun h => absurd h f0, fun h => absurd h f4, by omega, hn⟩
        obtain ⟨v, w, x, rest, hr, l1, l2, k1, k2, j1, j2, f0, f4, hc, hn⟩ := key
        refine ⟨isScalarValue_iff.2 (by omega), ?_, rest, ?_⟩ <;> unfold encodeValue <;> dsimp only <;> rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        · rw [hn]; rfl
        · rw [hr]; simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]; omega
      · have hn : first utf8 u = none := by
          unfold first; dsimp only
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [follow, step, hn] at h; cases h

/-! ## Whole sequences -/

theorem pieceAtStart_encodeValue (form : EncodingForm) {c : Nat} (hc : isScalarValue c = true) (rest : List Nat) :
    form.pieceAtStart (form.encodeValue c ++ rest) = .value c (form.encodeValue c).length := by rw [pieceAtStart, form.follow_encodeValue hc rest]

theorem of_pieceAtStart {form : EncodingForm} {units : List Nat} {c n : Nat} (h : form.pieceAtStart units = .value c n) :
    isScalarValue c = true ∧ n = (form.encodeValue c).length ∧ ∃ rest, units = form.encodeValue c ++ rest := by
  rw [pieceAtStart] at h
  split at h
  · next c' n' hf => cases h; exact of_follow hf
  · cases h

/-- A piece has a unit at least, so that going on behind it ends. -/
theorem one_le_length (form : EncodingForm) (units : List Nat) : 1 ≤ (form.pieceAtStart units).length := by
  cases h : form.pieceAtStart units with
  | value c n =>
    obtain ⟨_, hn, _⟩ := of_pieceAtStart h
    have := List.length_pos_iff.2 (form.encodeValue_ne_nil c)
    rw [Piece.length, hn]; omega
  | illFormed n =>
    rw [pieceAtStart] at h
    split at h
    · cases h
    · cases h; rw [Piece.length]; omega

/-- With more steps than there are units nothing else comes of them. -/
theorem piecesWith_eq (form : EncodingForm) : ∀ (fuel : Nat) {units : List Nat}, units.length ≤ fuel → form.piecesWith fuel units = form.pieces units := by
  have key : ∀ (fuel more : Nat) {units : List Nat}, units.length ≤ fuel → units.length ≤ more → form.piecesWith fuel units = form.piecesWith more units := by
    intro fuel
    induction fuel with
    | zero => intro more units h _; cases units with | nil => cases more <;> rfl | cons u rest => simp at h
    | succ fuel ih =>
      intro more units h h'
      cases units with
      | nil => cases more <;> rfl
      | cons u rest =>
        cases more with
        | zero => simp at h'
        | succ more =>
          have := form.one_le_length (u :: rest)
          have hl : ((u :: rest).drop (form.pieceAtStart (u :: rest)).length).length ≤ rest.length := by rw [List.length_drop, List.length_cons]; omega
          rw [List.length_cons] at h h'
          show form.pieceAtStart (u :: rest) :: _ = form.pieceAtStart (u :: rest) :: _
          rw [ih more (by omega) (by omega)]
  exact fun fuel units h => key fuel units.length h (Nat.le_refl _)

/-- The pieces of a sequence are the one at its beginning and those of what comes behind it. -/
theorem pieces_eq (form : EncodingForm) {units : List Nat} (h : units ≠ []) : form.pieces units = form.pieceAtStart units :: form.pieces (units.drop (form.pieceAtStart units).length) := by
  cases units with
  | nil => exact absurd rfl h
  | cons u rest =>
    have := form.one_le_length (u :: rest)
    rw [pieces, List.length_cons]
    show form.pieceAtStart (u :: rest) :: form.piecesWith rest.length _ = _
    rw [form.piecesWith_eq _ (by rw [List.length_drop, List.length_cons]; omega)]

theorem pieces_encodeValue (form : EncodingForm) {c : Nat} (hc : isScalarValue c = true) (rest : List Nat) :
    form.pieces (form.encodeValue c ++ rest) = .value c (form.encodeValue c).length :: form.pieces rest := by
  rw [form.pieces_eq (by simp [form.encodeValue_ne_nil c]), form.pieceAtStart_encodeValue hc, Piece.length, List.drop_left]

/-- The values of some pieces, when each of them has one. -/
theorem mapM_cons (p : Piece) (rest : List Piece) : (p :: rest).mapM Piece.value? = match p.value?, rest.mapM Piece.value? with | some c, some text => some (c :: text) | _, _ => none := by
  rw [List.mapM_cons]
  cases p.value? with
  | none => rfl
  | some c => cases rest.mapM Piece.value? <;> rfl

theorem decode?_cons {form : EncodingForm} {units : List Nat} (h : units ≠ []) : form.decode? units =
    match (form.pieceAtStart units).value?, form.decode? (units.drop (form.pieceAtStart units).length) with | some c, some text => some (c :: text) | _, _ => none := by
  rw [decode?, form.pieces_eq h, mapM_cons]; rfl

theorem decode?_encodeValue (form : EncodingForm) {c : Nat} (hc : isScalarValue c = true) (rest : List Nat) : form.decode? (form.encodeValue c ++ rest) = (form.decode? rest).map (c :: ·) := by
  rw [decode?, form.pieces_encodeValue hc, mapM_cons, decode?]
  cases (form.pieces rest).mapM Piece.value? <;> rfl

theorem encode?_cons (form : EncodingForm) (c : Nat) (text : List Nat) :
    form.encode? (c :: text) = if isScalarValue c = true ∧ text.all isScalarValue = true then some (form.encodeValue c ++ text.flatMap form.encodeValue) else none := by
  rw [encode?, List.all_cons, List.flatMap_cons]; simp only [Bool.and_eq_true]

/-- spec 061 FR15, FR20: §3.9/prose-14, §3.9/prose-30, D85: for each form, a code unit sequence is decoded to a text exactly when the text has only scalar values and is encoded to the sequence. So two texts have two sequences, and a well-formed sequence is that of one text. [Unicode Standard: 3.9/prose-14/1 to 3, requirement-5/1, prose-30/1] -/
theorem decodes_iff (form : EncodingForm) {units text : List Nat} : form.decode? units = some text ↔ form.encode? text = some units := by
  constructor
  · intro h
    induction text generalizing units with
    | nil =>
      cases units with
      | nil => rfl
      | cons u rest => rw [decode?_cons (by simp)] at h; split at h <;> cases h
    | cons c text ih =>
      cases units with
      | nil => cases h
      | cons u rest =>
        rw [decode?_cons (by simp)] at h
        split at h
        · next d text' hd hr =>
          cases h
          cases hp : form.pieceAtStart (u :: rest) with
          | illFormed n => rw [hp] at hd; cases hd
          | value d n =>
            rw [hp] at hd hr; cases hd
            obtain ⟨hd, hn, behind, hu⟩ := of_pieceAtStart hp
            rw [hu, Piece.length, hn, List.drop_left] at hr
            have := ih hr
            rw [encode?] at this
            split at this
            · next ha => rw [encode?_cons, ite_eq_left ⟨hd, ha⟩, hu, Option.some.inj this]
            · cases this
        · cases h
  · intro h
    induction text generalizing units with
    | nil => cases h; rfl
    | cons c text ih =>
      rw [encode?_cons] at h
      split at h
      · next hc =>
        cases h
        rw [form.decode?_encodeValue hc.1, ih (units := text.flatMap form.encodeValue) (by rw [encode?, ite_eq_left hc.2])]; rfl
      · cases h

/-- spec 061 FR15, FR20: D84, D85 and §3.9/prose-15: a sequence is well-formed exactly when it is that of some text. [Unicode Standard: 3.2.4/requirement-2; 3.9/prose-15/1, prose-20, prose-25, prose-37, requirement-8] -/
theorem isWellFormed_iff (form : EncodingForm) {units : List Nat} : form.isWellFormed units = true ↔ ∃ text, form.encode? text = some units := by
  have key : ∀ pieces : List Piece, pieces.all (·.value?.isSome) = (pieces.mapM Piece.value?).isSome := by
    intro pieces
    induction pieces with
    | nil => rfl
    | cons p rest ih =>
      rw [List.all_cons, mapM_cons, ih]
      cases p.value? <;> cases rest.mapM Piece.value? <;> rfl
  rw [isWellFormed, key]
  show (form.decode? units).isSome = true ↔ _
  rw [Option.isSome_iff_exists]
  exact exists_congr fun text => form.decodes_iff

/-- spec 061 FR15, FR20: a well-formed sequence is decoded without U+FFFD in the place of anything. -/
theorem decode_of_decodes (form : EncodingForm) {units text : List Nat} (h : form.decode? units = some text) : form.decode units = text := by
  rw [decode?] at h
  rw [decode]
  generalize form.pieces units = pieces at h ⊢
  induction pieces generalizing text with
  | nil => cases h; rfl
  | cons p rest ih =>
    rw [mapM_cons] at h
    split at h
    · next c text' hc hr => cases h; rw [List.map_cons, hc, ih hr]; rfl
    · cases h

/-- spec 061 FR15, FR20: C10 and §3.9/requirement-10: whatever the units are, what is decoded has only scalar values: no surrogate and nothing beyond U+10FFFF is made of what is ill-formed. [Unicode Standard: 3.9/requirement-10/1, 2] -/
theorem isScalarValue_of_mem_decode (form : EncodingForm) (units : List Nat) : ∀ c ∈ form.decode units, isScalarValue c = true := by
  have key : ∀ (fuel : Nat) (units : List Nat), ∀ p ∈ form.piecesWith fuel units, ∀ c n, p = .value c n → isScalarValue c = true := by
    intro fuel
    induction fuel with
    | zero => intro units p hp; cases units <;> cases hp
    | succ fuel ih =>
      intro units p hp c n h
      cases units with
      | nil => cases hp
      | cons u rest =>
        rcases List.mem_cons.1 hp with rfl | hp
        · exact (of_pieceAtStart h).1
        · exact ih _ p hp c n h
  intro c hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
  cases p with
  | value c n => exact key _ _ _ hp c n rfl
  | illFormed n => show isScalarValue replacement = true; decide

/-- spec 061 FR15, FR20: §3.9/requirement-10, its last sentence, and §3.9.5/requirement-1: what is well-formed at the beginning is decoded as itself, whatever stands behind it. [Unicode Standard: 3.9/requirement-10/3; 3.9.5/requirement-1/3; explains: 3.9.5/requirement-1/1, 2] -/
theorem decode_encodeValue (form : EncodingForm) {c : Nat} (hc : isScalarValue c = true) (rest : List Nat) : form.decode (form.encodeValue c ++ rest) = c :: form.decode rest := by
  rw [decode, form.pieces_encodeValue hc]; rfl

/-- spec 061 FR15, FR20: D93, §3.9.4/requirement-1: a conversion gives a sequence exactly when the source is that of a text, and then it is the one of the same text in the other form. [Unicode Standard: 3.9.4/requirement-1/1, 3; explains: 3.9.4/requirement-1/2, 4] -/
theorem converts_iff {source target : EncodingForm} {units others : List Nat} : source.convert? target units = some others ↔ ∃ text, source.encode? text = some units ∧ target.encode? text = some others := by
  rw [convert?]
  cases h : source.decode? units with
  | none =>
    constructor
    · intro h'; cases h'
    · intro ⟨text, ht, _⟩
      rw [source.decodes_iff.2 ht] at h; cases h
  | some text =>
    have ht := source.decodes_iff.1 h
    have ha : text.all isScalarValue = true := by
      rw [encode?] at ht
      split at ht
      · next ha => exact ha
      · cases ht
    have he : target.encode? text = some (text.flatMap target.encodeValue) := by rw [encode?, ite_eq_left ha]
    rw [Option.map_some, Option.some.injEq]
    refine ⟨fun e => ⟨text, ht, by rw [he, e]⟩, fun ⟨text', ht', h'⟩ => ?_⟩
    rw [source.decodes_iff.2 ht'] at h
    cases h
    rw [he] at h'; exact Option.some.inj h'

end EncodingForm

end Unicode
