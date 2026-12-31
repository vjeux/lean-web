import Pdf.Check

/-!
# Whatever references lead to is found (ISO 32000-2, 7.3.10; spec 070 FR15, FR22)

`Place.follow` and `Place.identifier?` take as many steps as the file has objects, and that is always enough. References on the way to an
object are all different ones, since one that comes again would lead in a circle for good; and each but the last one leads to a reference, so
that it is one of an object which is there.
-/

namespace Pdf

private instance : Std.LawfulEqCmp (compareLex (compareOn (Prod.fst : Nat × Nat → Nat)) (compareOn (Prod.snd : Nat × Nat → Nat))) where
  eq_of_compare := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    simp only [compareLex, compareOn] at h
    cases hc : compare a1 b1 <;> simp only [hc, Ordering.then] at h <;> try contradiction
    rw [Std.LawfulEqCmp.eq_of_compare hc, Std.LawfulEqCmp.eq_of_compare h]

/-- One step of a chain of references. An object that is not there is null (7.3.10). -/
def Place.step (place : Place) : Object → Option Object
  | .reference number generation => some (place.objects.getD (number, generation) .null)
  | _ => none

/-- So many steps from an object. -/
def Place.after (place : Place) : Nat → Object → Option Object
  | 0, object => some object
  | steps + 1, object => (place.step object).bind (place.after steps)

/-- That references lead from one object to another one that is none itself, in however many steps. -/
def Place.LeadsTo (place : Place) (object goal : Object) : Prop := ∃ steps, place.after steps object = some goal ∧ place.step goal = none

theorem Place.after_add (place : Place) (first second : Nat) (object : Object) :
    place.after (first + second) object = (place.after first object).bind (place.after second) := by
  induction first generalizing object with
  | zero => rw [Nat.zero_add]; rfl
  | succ first again =>
    rw [Nat.succ_add, Place.after, Place.after]
    cases place.step object with
    | none => rfl
    | some one => exact again one

/-- Which reference stands after some steps. -/
def Place.keyAfter (place : Place) (object : Object) (steps : Nat) : Nat × Nat := ((place.after steps object).bind Object.reference?).getD (0, 0)

/-- Before the end there are only references. -/
theorem Place.reference_of_after {place : Place} {steps : Nat} {object goal : Object} (is : place.after steps object = some goal) {before : Nat}
    (less : before < steps) : place.after before object = some (.reference (place.keyAfter object before).1 (place.keyAfter object before).2) := by
  obtain ⟨rest, rfl⟩ : ∃ rest, steps = before + (rest + 1) := ⟨steps - before - 1, by omega⟩
  rw [place.after_add] at is
  unfold Place.keyAfter
  cases own : place.after before object with
  | none => rw [own] at is; simp at is
  | some one =>
    rw [own] at is
    cases one with
    | reference number generation => simp [Object.reference?]
    | _ => simp [Place.after, Place.step] at is

/-- An object that is no reference ends the walk. -/
theorem Place.ends_once {place : Place} {steps : Nat} {object goal : Object} (is : place.after steps object = some goal)
    (isLast : place.step goal = none) {fewer : Nat} (less : fewer < steps) : place.after fewer object ≠ some goal := by
  intro own
  obtain ⟨rest, rfl⟩ : ∃ rest, steps = fewer + (rest + 1) := ⟨steps - fewer - 1, by omega⟩
  rw [place.after_add, own] at is
  simp [Place.after, isLast] at is

/-- No reference comes twice on the way to an object. -/
theorem Place.keys_differ {place : Place} {steps : Nat} {object goal : Object} (is : place.after steps object = some goal)
    (isLast : place.step goal = none) {a b : Nat} (order : a < b) (less : b < steps) : place.keyAfter object a ≠ place.keyAfter object b := by
  intro same
  have first := Place.reference_of_after is (Nat.lt_trans order less)
  have second := Place.reference_of_after is less
  have whole := is
  rw [show steps = b + (steps - b) by omega, place.after_add, second] at whole
  refine Place.ends_once is isLast (fewer := a + (steps - b)) (by omega) ?_
  rw [place.after_add, first, same]
  exact whole

/-- All references but the last one are to objects that are there. -/
theorem Place.contains_of_after {place : Place} {steps : Nat} {object goal : Object} (is : place.after steps object = some goal) {a : Nat}
    (less : a + 1 < steps) : place.objects.contains (place.keyAfter object a) = true := by
  have own := Place.reference_of_after is (before := a) (by omega)
  have next := Place.reference_of_after is less
  rw [place.after_add a 1, own] at next
  cases isThere : place.objects.contains (place.keyAfter object a) with
  | true => rfl
  | false => simp [Place.after, Place.step, Std.TreeMap.getD_eq_fallback_of_contains_eq_false isThere] at next

/-- So many different objects are no more than there are. -/
theorem Place.steps_le_size {place : Place} {object : Object} {steps : Nat}
    (differ : ∀ a b, a < b → b < steps → place.keyAfter object a ≠ place.keyAfter object b)
    (areThere : ∀ a, a < steps → place.objects.contains (place.keyAfter object a) = true) : steps ≤ place.objects.size := by
  have areDifferent : ((List.range steps).map (place.keyAfter object)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact List.pairwise_lt_range.imp_of_mem fun {a b} _ isB order => differ a b order (List.mem_range.mp isB)
  have within : (List.range steps).map (place.keyAfter object) ⊆ place.objects.keys := by
    intro key isIn
    obtain ⟨a, isBefore, rfl⟩ := List.mem_map.mp isIn
    exact Std.TreeMap.mem_keys.mpr (Std.TreeMap.contains_iff_mem.mp (areThere a (List.mem_range.mp isBefore)))
  have := areDifferent.length_le_of_subset within
  rwa [List.length_map, List.length_range, Std.TreeMap.length_keys] at this

/-- The walk to an object that is there is no longer than the file has objects. -/
theorem Place.steps_le_of_contains {place : Place} {steps : Nat} {object goal : Object} (is : place.after (steps + 1) object = some goal)
    (isLast : place.step goal = none) (isThere : place.objects.contains (place.keyAfter object steps) = true) : steps + 1 ≤ place.objects.size :=
  Place.steps_le_size (fun _ _ order less => Place.keys_differ is isLast order less) fun a less =>
    if h : a = steps then h ▸ isThere else Place.contains_of_after is (by omega)

theorem Place.go_of_after {place : Place} {steps : Nat} {object goal : Object} (is : place.after steps object = some goal)
    (isLast : place.step goal = none) (more : Nat) (enough : steps ≤ more) : Place.follow.go place more object = goal := by
  induction steps generalizing object more with
  | zero =>
    cases Option.some.inj is
    cases goal with
    | reference number generation => simp [Place.step] at isLast
    | _ => cases more <;> rfl
  | succ steps again =>
    cases object with
    | reference number generation => cases more with
      | zero => omega
      | succ more => exact again (by simpa [Place.after, Place.step] using is) more (by omega)
    | _ => simp [Place.after, Place.step] at is

theorem Place.go_of_reference {place : Place} {steps : Nat} {object : Object} {number generation : Nat}
    (is : place.after steps object = some (.reference number generation)) : Place.follow.go place steps object = .null := by
  induction steps generalizing object with
  | zero => cases Option.some.inj is; rfl
  | succ steps again =>
    cases object with
    | reference _ _ => exact again (by simpa [Place.after, Place.step] using is)
    | _ => simp [Place.after, Place.step] at is

/-- spec 070 FR15, FR22: whatever object references lead to, in however many steps, is the one that `follow` gives. -/
theorem Place.follow_of_leadsTo {place : Place} {object goal : Object} (is : place.LeadsTo object goal) : place.follow object = goal := by
  obtain ⟨steps, is, isLast⟩ := is
  unfold Place.follow
  by_cases enough : steps ≤ place.objects.size
  · exact Place.go_of_after is isLast _ enough
  · obtain ⟨steps, rfl⟩ : ∃ own, steps = own + 1 := ⟨steps - 1, by omega⟩
    have few : steps ≤ place.objects.size :=
      Place.steps_le_size (fun _ _ order less => Place.keys_differ is isLast order (by omega)) fun a less => Place.contains_of_after is (by omega)
    have same : steps = place.objects.size := by omega
    cases isThere : place.objects.contains (place.keyAfter object steps) with
    | true => exact absurd (Place.steps_le_of_contains is isLast isThere) enough
    | false =>
      have own := Place.reference_of_after is (Nat.lt_succ_self steps)
      have : goal = .null := by
        rw [place.after_add, own] at is
        simpa [Place.after, Place.step, Std.TreeMap.getD_eq_fallback_of_contains_eq_false isThere, eq_comm] using is
      rw [this, ← same]
      exact Place.go_of_reference own

/-- spec 070 FR15, FR22: and where they lead to none, since they go in a circle, there is no object, which is null (7.3.10). -/
theorem Place.follow_of_circle {place : Place} {object : Object} (none : ∀ goal, ¬ place.LeadsTo object goal) : place.follow object = .null := by
  suffices all : ∀ (more : Nat) (object : Object), (∃ goal, place.LeadsTo object goal) ∨ Place.follow.go place more object = .null from
    (all _ object).resolve_left fun ⟨goal, is⟩ => none goal is
  intro more
  induction more with
  | zero =>
    intro object
    cases object with
    | reference _ _ => exact .inr rfl
    | _ => exact .inl ⟨_, 0, rfl, rfl⟩
  | succ more again =>
    intro object
    cases object with
    | reference number generation =>
      rcases again (place.objects.getD (number, generation) .null) with ⟨goal, steps, is, isLast⟩ | is
      · exact .inl ⟨goal, steps + 1, by simpa [Place.after, Place.step] using is, isLast⟩
      · exact .inr is
    | _ => exact .inl ⟨_, 0, rfl, rfl⟩

/-- spec 070 FR15, FR22: the last reference on the way to an object that is there is the one that `identifier?` says, however many come
before it. -/
theorem Place.identifier_of_after {place : Place} {steps : Nat} {object goal : Object} {number generation : Nat}
    (is : place.after steps object = some (.reference number generation)) (isThere : place.objects[(number, generation)]? = some goal)
    (isLast : place.step goal = none) : place.identifier? object = some (number, generation) := by
  have gives : place.objects.getD (number, generation) .null = goal := by rw [Std.TreeMap.getD_eq_getD_getElem?, isThere]; rfl
  have whole : place.after (steps + 1) object = some goal := by rw [place.after_add, is]; simp [Place.after, Place.step, gives]
  have key : place.keyAfter object steps = (number, generation) := by simp [Place.keyAfter, is, Object.reference?]
  have enough : steps + 1 ≤ place.objects.size := Place.steps_le_of_contains whole isLast (by
    rw [key]; exact Std.TreeMap.contains_iff_mem.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [isThere]; rfl)))
  unfold Place.identifier?
  suffices all : ∀ (steps more : Nat) (object : Object) (last : Option (Nat × Nat)),
      place.after steps object = some (.reference number generation) → steps + 1 ≤ more → Place.identifier?.go place more object last = some (number, generation) from all _ _ _ _ is enough
  intro steps
  induction steps with
  | zero =>
    intro more object last is enough
    cases Option.some.inj is
    obtain ⟨more, rfl⟩ : ∃ own, more = own + 1 := ⟨more - 1, by omega⟩
    show Place.identifier?.go place more (place.objects.getD (number, generation) .null) (some (number, generation)) = _
    rw [gives]
    cases goal with
    | reference _ _ => simp [Place.step] at isLast
    | _ => cases more <;> rfl
  | succ steps again =>
    intro more object last is enough
    obtain ⟨more, rfl⟩ : ∃ own, more = own + 1 := ⟨more - 1, by omega⟩
    cases object with
    | reference _ _ => exact again more _ _ (by simpa [Place.after, Place.step] using is) (by omega)
    | _ => simp [Place.after, Place.step] at is

end Pdf
