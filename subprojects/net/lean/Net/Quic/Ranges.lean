/-!
# Sets of numbers that have few gaps

Which bytes of a stream were acknowledged, which were lost, and which packets have come: sets of numbers with a few gaps. `Ranges` has such a
set by its parts, as an ACK frame has (see RFC 9000, 13.2.3).
-/

namespace Net.Quic

/-- A set of numbers by its parts: each is its first number, and the one behind its last. They are in their order, with a gap between each
two. -/
structure Ranges where
  parts : List (Nat × Nat) := []
deriving DecidableEq, Repr

namespace Ranges

/-- Whether a number is in it. -/
def has (own : Ranges) (number : Nat) : Bool :=
  own.parts.any fun (start, stop) => start ≤ number && number < stop

/-- With another part, which takes those that it touches into it. -/
def put : List (Nat × Nat) → (start stop : Nat) → List (Nat × Nat)
  | [], start, stop => [(start, stop)]
  | (first, last) :: rest, start, stop =>
    if stop < first then (start, stop) :: (first, last) :: rest
    else if last < start then (first, last) :: put rest start stop
    else put rest (min first start) (max last stop)

/-- With the numbers from `start` up to the one before `stop`. -/
def add (own : Ranges) (start stop : Nat) : Ranges :=
  if start < stop then { parts := put own.parts start stop } else own

/-- Without the numbers of a part. -/
def cut : List (Nat × Nat) → (start stop : Nat) → List (Nat × Nat)
  | [], _, _ => []
  | (first, last) :: rest, start, stop =>
    let behind := if max first stop < last then (max first stop, last) :: cut rest start stop else cut rest start stop
    if first < min last start then (first, min last start) :: behind else behind

/-- Without the numbers from `start` up to the one before `stop`. -/
def without (own : Ranges) (start stop : Nat) : Ranges :=
  if start < stop then { parts := cut own.parts start stop } else own

/-- Without those of another set. -/
def minus (own other : Ranges) : Ranges :=
  other.parts.foldl (fun own (start, stop) => own.without start stop) own

/-- The first number from `start` on that is not in it. -/
def reach (own : Ranges) (start : Nat) : Nat :=
  ((own.parts.find? fun (first, last) => first ≤ start && start < last).map (·.2)).getD start

/-- With at most so many parts, and one: the first gaps are filled, so that all below counts as there. -/
def fill (own : Ranges) (most : Nat) : Ranges :=
  { parts := go own.parts }
where
  go : List (Nat × Nat) → List (Nat × Nat)
    | (start, last) :: (next, stop) :: rest => if most ≤ rest.length + 1 then go ((min start next, max last stop) :: rest) else (start, last) :: (next, stop) :: rest
    | other => other
  termination_by parts => parts.length

/-- With at most so many parts: the smallest numbers are gone. [RFC 9000: 13.2.3/10] -/
def latest (own : Ranges) (most : Nat) : Ranges :=
  { parts := own.parts.drop (own.parts.length - most) }

/-- Whether no number is in it. -/
def isEmpty (own : Ranges) : Bool :=
  own.parts.isEmpty

/-- The one behind the largest number. -/
def stop (own : Ranges) : Nat :=
  (own.parts.getLast?.map (·.2)).getD 0

/-! ## They are sets -/

theorem has_cons (part : Nat × Nat) (rest : List (Nat × Nat)) (number : Nat) :
    (Ranges.mk (part :: rest)).has number = ((part.1 ≤ number && number < part.2) || (Ranges.mk rest).has number) := by
  simp [has]

theorem has_put (parts : List (Nat × Nat)) (start stop number : Nat) (h : start < stop) :
    (Ranges.mk (put parts start stop)).has number = ((Ranges.mk parts).has number || (start ≤ number && number < stop)) := by
  induction parts generalizing start stop with
  | nil => simp [put, has]
  | cons part rest ih =>
    obtain ⟨first, last⟩ := part
    unfold put
    split
    · rw [has_cons, Bool.or_comm]
    · split
      · rw [has_cons, ih start stop h, has_cons, Bool.or_assoc]
      · rw [ih _ _ (by omega), has_cons]
        cases (Ranges.mk rest).has number
        · rw [Bool.eq_iff_iff]
          simp only [Bool.false_or, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          omega
        · simp

/-- spec 069 FR9: with other numbers it has these and those that it had. -/
theorem has_add (own : Ranges) (start stop number : Nat) :
    (own.add start stop).has number = (own.has number || (start ≤ number && number < stop)) := by
  unfold add
  split
  · exact has_put _ _ _ _ ‹_›
  · have : (decide (start ≤ number) && decide (number < stop)) = false := by
      rw [Bool.eq_false_iff]; simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [this, Bool.or_false]

theorem has_cut (parts : List (Nat × Nat)) (start stop number : Nat) (h : start < stop) :
    (Ranges.mk (cut parts start stop)).has number = ((Ranges.mk parts).has number && !(start ≤ number && number < stop)) := by
  induction parts with
  | nil => simp [cut, has]
  | cons part rest ih =>
    obtain ⟨first, last⟩ := part
    have put (is : Prop) [Decidable is] (part : Nat × Nat) (rest : List (Nat × Nat)) :
        (Ranges.mk (if is then part :: rest else rest)).has number =
          ((decide is && (part.1 ≤ number && number < part.2)) || (Ranges.mk rest).has number) := by
      split <;> rename_i own <;> simp [has_cons, own]
    simp only [cut, put, has_cons, ih]
    cases (Ranges.mk rest).has number <;>
    · rw [Bool.eq_iff_iff]
      simp only [Bool.false_and, Bool.true_and, Bool.or_false, Bool.or_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega

/-- spec 069 FR9: without some numbers it has those that it had and that are none of them. -/
theorem has_without (own : Ranges) (start stop number : Nat) :
    (own.without start stop).has number = (own.has number && !(start ≤ number && number < stop)) := by
  unfold without
  split
  · exact has_cut _ _ _ _ ‹_›
  · have : (decide (start ≤ number) && decide (number < stop)) = false := by
      rw [Bool.eq_false_iff]; simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [this, Bool.not_false, Bool.and_true]

/-- spec 069 FR9: without another set it has those that it had and that are not in that one. -/
theorem has_minus (own other : Ranges) (number : Nat) : (own.minus other).has number = (own.has number && !other.has number) := by
  have all (parts : List (Nat × Nat)) (own : Ranges) :
      (parts.foldl (fun own (start, stop) => own.without start stop) own).has number =
        (own.has number && !(Ranges.mk parts).has number) := by
    induction parts generalizing own with
    | nil => simp [has]
    | cons part rest ih =>
      rw [List.foldl_cons, ih, has_without, has_cons, Bool.not_or, Bool.and_assoc]
  exact all other.parts own

theorem reach_spec (own : Ranges) (start : Nat) :
    start ≤ own.reach start ∧ ∀ i, start ≤ i → i < own.reach start → own.has i = true := by
  unfold reach
  cases found : own.parts.find? fun (first, last) => first ≤ start && start < last with
  | none => exact ⟨Nat.le_refl _, fun i from' to => absurd to (by simp; omega)⟩
  | some part =>
    have inside := List.find?_some found
    simp only [Bool.and_eq_true, decide_eq_true_eq] at inside
    refine ⟨by simp only [Option.map_some, Option.getD_some]; omega, fun i from' to => ?_⟩
    simp only [Option.map_some, Option.getD_some] at to
    exact List.any_eq_true.mpr ⟨part, List.mem_of_find?_eq_some found, by simp; omega⟩

/-- spec 069 FR9: what is filled loses no number. -/
theorem has_fill (own : Ranges) (most number : Nat) (has : own.has number = true) : (own.fill most).has number = true := by
  have all (length : Nat) (parts : List (Nat × Nat)) (le : parts.length ≤ length) (has : (Ranges.mk parts).has number = true) :
      (Ranges.mk (fill.go most parts)).has number = true := by
    induction length generalizing parts with
    | zero => rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp le)] at has; simp [Ranges.has] at has
    | succ length ih =>
      match parts, le, has with
      | [], _, has => simp [Ranges.has] at has
      | [part], _, has => simpa [fill.go] using has
      | (start, last) :: (next, stop) :: rest, le, has =>
        rw [fill.go]
        split
        · refine ih _ (by simp only [List.length_cons] at le ⊢; omega) ?_
          rw [has_cons, has_cons] at has
          rw [has_cons]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at has ⊢
          rcases has with in' | in' | in'
          · exact .inl (by omega)
          · exact .inl (by omega)
          · exact .inr in'
        · exact has
  exact all _ own.parts (Nat.le_refl _) has

/-! ## Their parts stay in order -/

/-- The parts from `low` on are in their order: none of them is empty, and there is a gap between each two. -/
def From : (low : Nat) → List (Nat × Nat) → Prop
  | _, [] => True
  | low, (start, stop) :: rest => low ≤ start ∧ start < stop ∧ From (stop + 1) rest

/-- What holds of every set here. -/
def Ordered (own : Ranges) : Prop := From 0 own.parts

theorem From.mono {low other : Nat} {parts : List (Nat × Nat)} (h : From low parts) (le : other ≤ low) : From other parts := by
  cases parts with
  | nil => trivial
  | cons part rest => exact ⟨Nat.le_trans le h.1, h.2⟩

theorem from_put {low : Nat} {parts : List (Nat × Nat)} (h : From low parts) {start stop : Nat} (le : low ≤ start) (lt : start < stop) :
    From low (put parts start stop) := by
  induction parts generalizing low start stop with
  | nil => exact ⟨le, lt, trivial⟩
  | cons part rest ih =>
    obtain ⟨first, last⟩ := part
    obtain ⟨low', some', rest'⟩ := h
    unfold put
    split
    · exact ⟨le, lt, by omega, some', rest'⟩
    · split
      · exact ⟨low', some', ih rest' (by omega) lt⟩
      · exact ih (rest'.mono (by omega)) (by omega) (by omega)

theorem from_cut {low : Nat} {parts : List (Nat × Nat)} (h : From low parts) {start stop : Nat} (lt : start < stop) : From low (cut parts start stop) := by
  induction parts generalizing low with
  | nil => trivial
  | cons part rest ih =>
    obtain ⟨first, last⟩ := part
    obtain ⟨low', some', rest'⟩ := h
    have rest'' := ih rest'
    simp only [cut]
    split <;> split
    · exact ⟨low', by assumption, by omega, by assumption, rest''⟩
    · exact ⟨low', by assumption, rest''.mono (by omega)⟩
    · exact ⟨by omega, by assumption, rest''⟩
    · exact rest''.mono (by omega)

theorem ordered_add {own : Ranges} (h : own.Ordered) (start stop : Nat) : (own.add start stop).Ordered := by
  unfold add
  split
  · exact from_put h (Nat.zero_le _) ‹_›
  · exact h

theorem ordered_without {own : Ranges} (h : own.Ordered) (start stop : Nat) : (own.without start stop).Ordered := by
  unfold without
  split
  · exact from_cut h ‹_›
  · exact h

theorem ordered_minus {own : Ranges} (h : own.Ordered) (other : Ranges) : (own.minus other).Ordered := by
  have all (parts : List (Nat × Nat)) (own : Ranges) (h : own.Ordered) : (parts.foldl (fun own (start, stop) => own.without start stop) own).Ordered := by
    induction parts generalizing own with
    | nil => exact h
    | cons part rest ih => exact ih _ (ordered_without h _ _)
  exact all _ _ h

theorem From.drop {low : Nat} {parts : List (Nat × Nat)} (h : From low parts) (count : Nat) : From low (parts.drop count) := by
  induction count generalizing low parts with
  | zero => exact h
  | succ count ih =>
    cases parts with
    | nil => trivial
    | cons part rest => exact ih (h.2.2.mono (by have := h.1; have := h.2.1; omega))

theorem ordered_latest {own : Ranges} (h : own.Ordered) (most : Nat) : (own.latest most).Ordered :=
  From.drop h _

/-- In the other order, each part ends before the one in front of it begins. -/
theorem From.pairwise {low : Nat} {parts : List (Nat × Nat)} (h : From low parts) :
    parts.Pairwise (fun a b => a.2 < b.1) ∧ ∀ part ∈ parts, low ≤ part.1 ∧ part.1 < part.2 := by
  induction parts generalizing low with
  | nil => exact ⟨.nil, fun _ h => nomatch h⟩
  | cons part rest ih =>
    obtain ⟨low', some', rest'⟩ := h
    obtain ⟨pairs, each⟩ := ih rest'
    refine ⟨.cons (fun other there => ?_) pairs, fun other there => ?_⟩
    · have := (each other there).1; omega
    · cases there with
      | head => exact ⟨low', some'⟩
      | tail _ there => have := each other there; exact ⟨by omega, this.2⟩

end Ranges

end Net.Quic
