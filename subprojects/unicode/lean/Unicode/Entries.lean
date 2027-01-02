import Unicode.Table

/-!
# What holds of every entry of a table

A table of mappings has a number for each of 2,097,152 places, and only some thousands are not 0. `Table.check` looks at these,
and `Table.check_spec` says that what it finds holds for every code point: so the kernel's work grows with the entries and not
with the code points. Where its memory for all entries would be more than a small machine has, `Table.checkWithin` takes them in parts.
-/

namespace Unicode

/-- Whether something holds of each digit that is not 0, with its place; the lowest one is at `start`. -/
def checkDigits (width size : Nat) (p : Nat → Nat → Bool) : (count number start : Nat) → Bool
  | 0, _, _ => true
  | count + 1, number, start => match number with
    | 0 => true
    | number + 1 => match Nat.mod (number + 1) size with
      | 0 => checkDigits width size p count (Nat.shiftRight (number + 1) width) (start + 1)
      | digit + 1 => p start (digit + 1) && checkDigits width size p count (Nat.shiftRight (number + 1) width) (start + 1)

/-- Whether something holds of one number at each of `count` places from `start` on. -/
def checkPlaces (p : Nat → Nat → Bool) (value : Nat) : (count start : Nat) → Bool
  | 0, _ => true
  | count + 1, start => p start value && checkPlaces p value count (start + 1)

/-- Whether something holds of each number that is not 0 in a tree, with its place; `start` is the first place. -/
def Trie.check (width size digits : Nat) (p : Nat → Nat → Bool) : Trie → (places start : Nat) → Bool
  | all value, places, start => match value with
    | 0 => true
    | value + 1 => checkPlaces p (value + 1) places start
  | leaf a b c d e f g h, _, start =>
    let of := checkDigits width size p digits
    of a start && of b (Nat.add start digits) && of c (Nat.add start (Nat.mul digits 2)) &&
        of d (Nat.add start (Nat.mul digits 3)) &&
      of e (Nat.add start (Nat.mul digits 4)) && of f (Nat.add start (Nat.mul digits 5)) &&
          of g (Nat.add start (Nat.mul digits 6)) &&
      of h (Nat.add start (Nat.mul digits 7))
  | node low high, places, start =>
    low.check width size digits p (Nat.div places 2) start &&
        high.check width size digits p (Nat.div places 2) (Nat.add start (Nat.div places 2))

/-- Whether something holds of each place of a table that has a number other than 0, and of that number. -/
def Table.check (t : Table) (p : Nat → Nat → Bool) : Bool := t.root.check t.width t.size t.digits p (Nat.mul 2 t.half) 0

/-- Whether each leaf has as many places as there are where it is. -/
def Trie.hasLeaves (digits : Nat) : Trie → (places : Nat) → Bool
  | all _, _ => true
  | leaf _ _ _ _ _ _ _ _, places => Nat.beq places (Nat.mul 8 digits)
  | node low high, places =>
    Nat.beq places (Nat.mul 2 (Nat.div places 2)) && low.hasLeaves digits (Nat.div places 2) &&
        high.hasLeaves digits (Nat.div places 2)

theorem checkDigits_spec {width size : Nat} {p : Nat → Nat → Bool} {count number start : Nat}
    (h : checkDigits width size p count number start = true) {r : Nat} (hr : r < count) (hn : number >>> (width * r) % size ≠ 0) :
    p (start + r) (number >>> (width * r) % size) = true := by
  induction count generalizing number start r with
  | zero => omega
  | succ count ih =>
    cases number with
    | zero => simp at hn
    | succ number =>
      have hstep : checkDigits width size p (count + 1) (number + 1) start =
          match (number + 1) % size with
          | 0 => checkDigits width size p count ((number + 1) >>> width) (start + 1)
          | digit + 1 => p start (digit + 1) && checkDigits width size p count ((number + 1) >>> width) (start + 1) := rfl
      rw [hstep] at h
      have hrest : checkDigits width size p count ((number + 1) >>> width) (start + 1) = true := by
        split at h
        · exact h
        · exact (Bool.and_eq_true_iff.1 h).2
      cases r with
      | zero =>
        simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero] at hn ⊢
        split at h
        · next h0 => exact absurd h0 hn
        · next digit hd => rw [hd]; exact (Bool.and_eq_true_iff.1 h).1
      | succ r =>
        have hs : (number + 1) >>> (width * (r + 1)) = (number + 1) >>> width >>> (width * r) := by
          rw [Nat.mul_succ, Nat.add_comm (width * r) width, Nat.shiftRight_add]
        rw [hs] at hn ⊢
        rw [show start + (r + 1) = start + 1 + r by omega]
        exact ih hrest (by omega) hn

theorem checkPlaces_spec {p : Nat → Nat → Bool} {value count start : Nat} (h : checkPlaces p value count start = true) {i : Nat}
    (hi : i < count) : p (start + i) value = true := by
  induction count generalizing start i with
  | zero => omega
  | succ count ih =>
    obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.1 h
    cases i with
    | zero => exact h0
    | succ i => rw [show start + (i + 1) = start + 1 + i by omega]; exact ih h1 (by omega)

theorem Trie.check_spec {width size digits : Nat} (hd : 0 < digits) {p : Nat → Nat → Bool} {t : Trie} {places start : Nat}
    (ht : t.hasLeaves digits places = true) (h : t.check width size digits p places start = true) {i : Nat} (hi : i < places)
    (hn : t.get width size digits (places / 2) i ≠ 0) : p (start + i) (t.get width size digits (places / 2) i) = true := by
  induction t generalizing places start i with
  | all value =>
    cases value with
    | zero => exact absurd rfl hn
    | succ value => exact checkPlaces_spec h hi
  | leaf a b c d e f g h' =>
    have hp : places = 8 * digits := Nat.eq_of_beq_eq_true ht
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < digits ∧ i = digits * q + r :=
      ⟨i / digits, i % digits, Nat.mod_lt _ hd, (Nat.div_add_mod i digits).symm⟩
    have hget : (leaf a b c d e f g h').get width size digits (places / 2) (digits * q + r) =
        ofEight a b c d e f g h' q >>> (width * r) % size := by
      show ofEight a b c d e f g h' ((digits * q + r) / digits) >>> (width * ((digits * q + r) % digits)) % size = _
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hq : q < 8 := by
      apply Nat.lt_of_mul_lt_mul_left (a := digits); omega
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    rw [hget] at hn ⊢
    match q, hq with
    | 0, _ => rw [show start + (digits * 0 + r) = start + r by omega]; exact checkDigits_spec h0 hr hn
    | 1, _ => rw [show start + (digits * 1 + r) = start + digits + r by omega]; exact checkDigits_spec h1 hr hn
    | 2, _ => rw [← Nat.add_assoc]; exact checkDigits_spec h2 hr hn
    | 3, _ => rw [← Nat.add_assoc]; exact checkDigits_spec h3 hr hn
    | 4, _ => rw [← Nat.add_assoc]; exact checkDigits_spec h4 hr hn
    | 5, _ => rw [← Nat.add_assoc]; exact checkDigits_spec h5 hr hn
    | 6, _ => rw [← Nat.add_assoc]; exact checkDigits_spec h6 hr hn
    | 7, _ => rw [← Nat.add_assoc]; exact checkDigits_spec h7 hr hn
  | node low high ihl ihh =>
    simp only [hasLeaves, Bool.and_eq_true] at ht
    obtain ⟨⟨hp, hl⟩, hh⟩ := ht
    have hp : places = 2 * (places / 2) := Nat.eq_of_beq_eq_true hp
    obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.1 h
    have hget : (node low high).get width size digits (places / 2) i = if places / 2 ≤ i then
        high.get width size digits (places / 2 / 2) (i - places / 2) else low.get width size digits (places / 2 / 2) i := by
      cases h : Nat.ble (places / 2) i with
      | true =>
        simp only [Nat.le_of_ble_eq_true h, ite_true]
        rw [get_node, h]; rfl
      | false =>
        have hn : ¬ places / 2 ≤ i := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
        simp only [hn, ite_false]
        rw [get_node, h]; rfl
    rw [hget] at hn ⊢
    split at hn
    · next hle =>
      simp only [hle, ite_true]
      rw [show start + i = start + places / 2 + (i - places / 2) by omega]
      exact ihh (places := places / 2) hh h1 (by omega) hn
    · next hle =>
      simp only [hle, ite_false]
      exact ihl (places := places / 2) hl h0 (by omega) hn

/-- What `Table.check` finds holds of every place that has a number other than 0. -/
theorem Table.check_spec {t : Table} (hd : Nat.blt 0 t.digits = true) (ht : t.root.hasLeaves t.digits (Nat.mul 2 t.half) = true)
    {p : Nat → Nat → Bool} (h : t.check p = true) {i : Nat} (hn : t.get i ≠ 0) : p i (t.get i) = true := by
  by_cases hi : i < 2 * t.half
  · have hb : Nat.blt i (Nat.add t.half t.half) = true := Nat.blt_eq.mpr (by show i < t.half + t.half; omega)
    have hd : 0 < t.digits := by simpa [Nat.blt_eq] using hd
    have hg : t.get i = t.root.get t.width t.size t.digits t.half i := by rw [get, hb]
    rw [hg] at hn ⊢
    have hh : Nat.mul 2 t.half / 2 = t.half := by show 2 * t.half / 2 = _; omega
    have := Trie.check_spec hd ht h (i := i) hi (by rw [hh]; exact hn)
    rw [show Nat.mul 2 t.half / 2 = t.half by show 2 * t.half / 2 = _; omega, Nat.zero_add] at this
    exact this
  · have hb : Nat.blt i (Nat.add t.half t.half) = false := by
      rw [Bool.eq_false_iff]; intro h; have : i < t.half + t.half := by simpa [Nat.blt_eq] using h
      omega
    exact absurd (by rw [get, hb]) hn

/-! ## A check in parts -/

theorem checkDigits_of {width size : Nat} {p q r : Nat → Nat → Bool} (h : ∀ c n, p c n = true → q c n = true → r c n = true) {count number start : Nat}
    (hp : checkDigits width size p count number start = true) (hq : checkDigits width size q count number start = true) : checkDigits width size r count number start = true := by
  induction count generalizing number start with
  | zero => rfl
  | succ count ih =>
    cases number with
    | zero => rfl
    | succ number =>
      have step (p : Nat → Nat → Bool) : checkDigits width size p (count + 1) (number + 1) start =
          match (number + 1) % size with
          | 0 => checkDigits width size p count ((number + 1) >>> width) (start + 1)
          | digit + 1 => p start (digit + 1) && checkDigits width size p count ((number + 1) >>> width) (start + 1) := rfl
      rw [step] at hp hq ⊢
      cases hn : (number + 1) % size with
      | zero => rw [hn] at hp hq; exact ih hp hq
      | succ digit =>
        rw [hn] at hp hq
        obtain ⟨p1, p2⟩ := Bool.and_eq_true_iff.1 hp
        obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.1 hq
        exact Bool.and_eq_true_iff.2 ⟨h _ _ p1 q1, ih p2 q2⟩

theorem checkPlaces_of {p q r : Nat → Nat → Bool} (h : ∀ c n, p c n = true → q c n = true → r c n = true) {value count start : Nat}
    (hp : checkPlaces p value count start = true) (hq : checkPlaces q value count start = true) : checkPlaces r value count start = true := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    obtain ⟨p1, p2⟩ := Bool.and_eq_true_iff.1 hp
    obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.1 hq
    exact Bool.and_eq_true_iff.2 ⟨h _ _ p1 q1, ih p2 q2⟩

theorem Trie.check_of {width size digits : Nat} {p q r : Nat → Nat → Bool} (h : ∀ c n, p c n = true → q c n = true → r c n = true) {t : Trie} {places start : Nat}
    (hp : t.check width size digits p places start = true) (hq : t.check width size digits q places start = true) : t.check width size digits r places start = true := by
  induction t generalizing places start with
  | all value => cases value with
    | zero => rfl
    | succ value => exact checkPlaces_of h hp hq
  | leaf a b c d e f g z =>
    simp only [check, Bool.and_eq_true] at hp hq ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨p0, p1⟩, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩ := hp
    obtain ⟨⟨⟨⟨⟨⟨⟨q0, q1⟩, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩ := hq
    exact ⟨⟨⟨⟨⟨⟨⟨checkDigits_of h p0 q0, checkDigits_of h p1 q1⟩, checkDigits_of h p2 q2⟩, checkDigits_of h p3 q3⟩, checkDigits_of h p4 q4⟩, checkDigits_of h p5 q5⟩, checkDigits_of h p6 q6⟩,
      checkDigits_of h p7 q7⟩
  | node low high ihl ihh =>
    obtain ⟨p1, p2⟩ := Bool.and_eq_true_iff.1 hp
    obtain ⟨q1, q2⟩ := Bool.and_eq_true_iff.1 hq
    exact Bool.and_eq_true_iff.2 ⟨ihl p1 q1, ihh p2 q2⟩

/-- What follows at each place from what two checks find there holds of the whole table. -/
theorem Table.check_of {t : Table} {p q r : Nat → Nat → Bool} (h : ∀ c n, p c n = true → q c n = true → r c n = true) (hp : t.check p = true) (hq : t.check q = true) : t.check r = true :=
  Trie.check_of h hp hq

/-- Whether something holds of the entries of a table from one place on and before another one. Nothing is calculated of the others, so the kernel's memory grows with the entries of the range. -/
def Table.checkWithin (t : Table) (first last : Nat) (p : Nat → Nat → Bool) : Bool :=
  t.check fun c n => match Nat.ble first c, Nat.blt c last with
    | true, true => p c n
    | _, _ => true

/-- Two ranges that meet are one. -/
theorem Table.checkWithin_append {t : Table} {p : Nat → Nat → Bool} {a b c : Nat} (h1 : t.checkWithin a b p = true) (h2 : t.checkWithin b c p = true) : t.checkWithin a c p = true := by
  refine check_of (fun x n hp hq => ?_) h1 h2
  cases ha : Nat.ble a x <;> cases hc : Nat.blt x c <;> try rfl
  dsimp only
  cases hb : Nat.blt x b with
  | true => rw [ha, hb] at hp; exact hp
  | false =>
    have : Nat.ble b x = true := Nat.ble_eq_true_of_le (Nat.le_of_not_lt fun hlt => by rw [show Nat.blt x b = true from Nat.ble_eq_true_of_le hlt] at hb; cases hb)
    rw [this, hc] at hq; exact hq

/-- Whether something holds of the entries from a place on. -/
def Table.checkFrom (t : Table) (first : Nat) (p : Nat → Nat → Bool) : Bool :=
  t.check fun c n => match Nat.ble first c with
    | true => p c n
    | false => true

/-- A range and what comes behind it. -/
theorem Table.checkFrom_of_within {t : Table} {p : Nat → Nat → Bool} {a b : Nat} (h1 : t.checkWithin a b p = true) (h2 : t.checkFrom b p = true) : t.checkFrom a p = true := by
  refine check_of (fun x n hp hq => ?_) h1 h2
  cases ha : Nat.ble a x with
  | false => rfl
  | true => cases hb : Nat.blt x b with
    | true => rw [ha, hb] at hp; exact hp
    | false =>
      have : Nat.ble b x = true := Nat.ble_eq_true_of_le (Nat.le_of_not_lt fun hlt => by rw [show Nat.blt x b = true from Nat.ble_eq_true_of_le hlt] at hb; cases hb)
      rw [this] at hq; exact hq

/-- What holds before a place and from there on holds of the whole table. -/
theorem Table.check_of_parts {t : Table} {p : Nat → Nat → Bool} {a : Nat} (h1 : t.checkWithin 0 a p = true) (h2 : t.checkFrom a p = true) : t.check p = true := by
  refine check_of (fun x n hp hq => ?_) h1 h2
  cases hb : Nat.blt x a with
  | true => rw [show Nat.ble 0 x = true from Nat.ble_eq_true_of_le (Nat.zero_le x), hb] at hp; exact hp
  | false =>
    have : Nat.ble a x = true := Nat.ble_eq_true_of_le (Nat.le_of_not_lt fun hlt => by rw [show Nat.blt x a = true from Nat.ble_eq_true_of_le hlt] at hb; cases hb)
    rw [this] at hq; exact hq

end Unicode
