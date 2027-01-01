import Ecma.Machine.Addresses.Inside
import EcmaEngine.ExactCells

/-!
# What the exact model answers only adds cells

`answers_add` (spec 013 FR5): an answer about a calendar leaves each cell as it was, and has nothing in it but what is new. Other answers of an implementation have to show the same (`Own`).
-/

namespace Ecma.Machine.Addresses

open Ecma Ecma.Machine EcmaEngine

variable {p : Profile} {answers : Answers} {σ : Store}

/-- An answer, if there is one, leaves each cell as it was, and only new cells are in it and in what it made. None of these has [[Intrinsics]], or a collection that waits. -/
def Added (p : Profile) (answers : Answers) (σ : Store) (x : Option (Except Name (Val sorts × Store))) : Prop :=
  ∀ v τ, x = some (.ok (v, τ)) →
    (∀ r, Has (M := withAnswers p answers) σ r → Has (M := withAnswers p answers) τ r ∧ cellAt (M := withAnswers p answers) τ r = cellAt (M := withAnswers p answers) σ r) ∧
    (∀ r c, ¬Has (M := withAnswers p answers) σ r → cellAt (M := withAnswers p answers) τ r = some c →
      (∀ t ∈ c.leads hidden, ¬Has (M := withAnswers p answers) σ t ∧ Has (M := withAnswers p answers) τ t) ∧ (∀ q ∈ c.fields, q.1 ≠ n%"Intrinsics") ∧ NoneAsks c.suspended) ∧
    ∀ t ∈ v.refs, ¬Has (M := withAnswers p answers) σ t ∧ Has (M := withAnswers p answers) τ t

/-- Answers that only add cells, whatever the model answers beside. -/
class Own (answers : Answers) : Prop where
  own : ∀ (p : Profile) (others : Answers) {σ : Store} (what : Name) (args : List (Val sorts)), Added p others σ (answers what args σ)

/-- A field with another name, whatever is in it. -/
theorem named {f : Name} {v : Val sorts} (h : f ≠ n%"Intrinsics") : ((f, v) : Name × Val sorts).1 ≠ n%"Intrinsics" := h

theorem Added.none : Added p answers σ none := fun _ _ h => nomatch h
theorem Added.error {what : Name} : Added p answers σ (some (.error what)) := fun _ _ h => nomatch h

theorem Added.same {v : Val sorts} (hv : v.refs = []) : Added p answers σ (some (.ok (v, σ))) := fun _ _ h => by
  cases h
  have hc := exact_cells p answers
  exact ⟨fun _ hr => ⟨hr, rfl⟩, fun r c hr hx => absurd (hc.below (by rw [hx]; exact Option.some_ne_none _)) hr, fun t ht => by rw [hv] at ht; cases ht⟩

theorem Added.bind {α : Type} {o : Option α} {f : α → Option (Except Name (Val sorts × Store))} (hf : ∀ a, Added p answers σ (f a)) : Added p answers σ (o.bind f) := by
  cases o with
  | none => exact .none
  | some a => exact hf a

theorem mem_present_of {S : Sorts} {fs : List (Name × Val S)} {q : Name × Val S} (h : q ∈ present fs) : q ∈ fs := by
  induction fs with
  | nil => exact h
  | cons r fs ih =>
    obtain ⟨f, v⟩ := r
    rw [present] at h
    split at h
    · exact .tail _ (ih h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .head _
      · exact .tail _ (ih h)

/-- One more Record, which has nothing in it but what was added before. -/
theorem Added.alloc {τ : Store} {w : Val sorts} (h : Added p answers σ (some (.ok (w, τ)))) {k : Name} {fs : List (Name × Val sorts)}
    (hf : ∀ q ∈ fs, q.1 ≠ n%"Intrinsics" ∧ ∀ t ∈ q.2.refs, ¬Has (M := withAnswers p answers) σ t ∧ Has (M := withAnswers p answers) τ t) :
    Added p answers σ (some (.ok (.record (τ.alloc k fs).1, (τ.alloc k fs).2))) := fun _ _ he => by
  cases he
  have hc := exact_cells p answers
  have hn := has_alloc hc τ k fs
  obtain ⟨old, new, _⟩ := h _ _ rfl
  have later {r : Ref} (hr : Has (M := withAnswers p answers) τ r) : Has (M := withAnswers p answers) (τ.alloc k fs).2 r := by
    unfold Has; rw [show next (M := withAnswers p answers) (τ.alloc k fs).2 = _ from hc.next_alloc τ k fs]; exact Nat.lt_succ_of_lt hr
  have cells (r : Ref) := hc.alloc τ k fs r
  refine ⟨fun r hr => ⟨later (old r hr).1, ?_⟩, fun r c hr hx => ?_, fun t ht => ?_⟩
  · refine (cells r).trans ?_
    rw [ite_eq_right (Nat.ne_of_lt (old r hr).1)]; exact (old r hr).2
  · rw [show cellAt (M := withAnswers p answers) (τ.alloc k fs).2 r = _ from cells r] at hx
    split at hx
    · cases hx
      refine ⟨fun t ht => ?_, fun q hq => (hf q (mem_present_of hq)).1, nofun⟩
      have ht : t ∈ Holds.refs (followed (M := withAnswers p answers) hidden (present fs)) := by simpa [Cell.leads, Holds.refs, allRefs] using ht
      obtain ⟨q, hq, ht⟩ := List.mem_flatMap.1 ht
      have := (hf q (mem_present_of (List.mem_filter.1 hq).1)).2 t ht
      exact ⟨this.1, later this.2⟩
    · have := new r c hr hx
      exact ⟨fun t ht => ⟨(this.1 t ht).1, later (this.1 t ht).2⟩, this.2⟩
  · cases List.mem_singleton.1 ht
    exact ⟨fun h => hn.1 (old _ h).1, hn.2⟩

/-! ## Calendars -/

theorem isoDate_own (day : Int) : Added p answers σ (some (.ok (Calendars.isoDate σ day))) := by
  unfold Calendars.isoDate
  split
  refine Added.alloc (.same (v := .undefined) rfl) fun q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> exact ⟨named (by decide), nofun⟩

theorem calendarDate_own (calendar : List Nat) (C : Calendars.Rule) (day : Int) : Added p answers σ (some (.ok (Calendars.calendarDate calendar C day σ))) := by
  have week : Added p answers σ (some (.ok (.record (σ.alloc n%"Year-Week Record" [(n%"Week", .undefined), (n%"Year", .undefined)]).1,
      (σ.alloc n%"Year-Week Record" [(n%"Week", .undefined), (n%"Year", .undefined)]).2))) := Added.alloc (.same (v := .undefined) rfl) fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact ⟨named (by decide), nofun⟩
  have hw := (week _ _ rfl).2.2
  refine Added.alloc week fun q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  have none_ {v : Val sorts} (h : v.refs = []) : ∀ t ∈ v.refs, ¬Has (M := withAnswers p answers) σ t ∧
      Has (M := withAnswers p answers) (σ.alloc n%"Year-Week Record" [(n%"Week", .undefined), (n%"Year", .undefined)]).2 t := fun t ht => by rw [h] at ht; cases ht
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨named (by decide), none_ (by simp only; split <;> rfl)⟩
  · exact ⟨named (by decide), none_ (by simp only; split <;> rfl)⟩
  all_goals first | exact ⟨named (by decide), none_ rfl⟩ | exact ⟨named (by decide), hw⟩

/-- spec 013 FR5: what the exact model answers about calendars only adds cells. -/
instance calendars_own : Own Calendars.answer where
  own p others {σ} what args := by
    unfold Calendars.answer
    split
    · split
      · exact .none
      · (repeat' split) <;> first
          | exact .none
          | exact isoDate_own _
          | exact calendarDate_own _ _ _
          | exact .same (by first | rfl | (split <;> rfl))
    · exact .none

/-- An implementation that answers nothing. -/
instance none_own : Own fun _ _ _ => none := ⟨fun _ _ _ _ _ => .none⟩

/-- spec 013 FR5: the exact model, with answers that only add cells, only adds cells. -/
theorem answers_add (p : Profile) (answers : Answers) [h : Own answers] : AnswersAdd (withAnswers p answers) := by
  have all {σ τ : Store} {what : Name} {args : List (Val sorts)} {v : Val sorts} (hv : (withAnswers p answers).implementation what args σ = some (.ok (v, τ))) :
      ∃ x, Added p answers σ x ∧ x = some (.ok (v, τ)) := by
    have h₁ := h.own p answers (σ := σ) what args
    have h₂ := calendars_own.own p answers (σ := σ) what args
    change (match answers what args σ with | some answer => some answer | none => Calendars.answer what args σ) = some (.ok (v, τ)) at hv
    revert hv h₁
    cases answers what args σ with
    | some x => exact fun h₁ hv => ⟨_, h₁, hv⟩
    | none => exact fun _ hv => ⟨_, h₂, hv⟩
  refine ⟨fun h r hr => ?_, fun h r c hr hc => ?_, fun h t ht => ?_⟩
  · obtain ⟨x, hx, e⟩ := all h; exact (hx _ _ e).1 r hr
  · obtain ⟨x, hx, e⟩ := all h
    have := (hx _ _ e).2.1 r c hr hc
    exact ⟨fun t ht => .inr (this.1 t ht), this.2⟩
  · obtain ⟨x, hx, e⟩ := all h; exact .inr ((hx _ _ e).2.2 t ht)

end Ecma.Machine.Addresses
