import Ecma.Lower.Alg

/-!
# What a condition that is made of others gives (§5.2)

"_a_ and _b_", "either _a_ or _b_" and "it is not the case that _a_", for every outcome of the parts: whether the whole holds, in which store the next part is asked, and that a part that fails makes the whole
fail. Each of these is a claim about all conditions, so none can hold where its parts say that it doesn't.

The machine has no condition "if _a_, then _b_": lowering makes "not _a_, or _b_" of it (`lowerCond_implies`), which holds only where `a` does not hold, or `b` does (`test_if_then`).
-/

namespace Ecma.Machine

variable {M : Model} {E : Env M} {L : Locals M} {σ σ₁ : M.Store} {c d : Test} {cs : List Test} {why : Fault}

/-- "it is not the case that _c_" -/
theorem test_not_ok {b : Bool} (h : test E L c σ = .ok b σ₁) : test E L (.not c) σ = .ok (!b) σ₁ := by show negate (test E L c σ) = _; rw [h]; rfl

theorem test_not_fail (h : test E L c σ = .fail why σ₁) : test E L (.not c) σ = .fail why σ₁ := by show negate (test E L c σ) = _; rw [h]; rfl

/-- "_c_ and …": the rest is asked where `c` holds, and else the whole does not hold. -/
theorem test_and_nil : test E L (.and []) σ = .ok true σ := rfl

theorem test_and_true (h : test E L c σ = .ok true σ₁) : test E L (.and (c :: cs)) σ = test E L (.and cs) σ₁ := by show ifTrue _ (test E L c σ) = _; rw [h]; rfl

theorem test_and_false (h : test E L c σ = .ok false σ₁) : test E L (.and (c :: cs)) σ = .ok false σ₁ := by show ifTrue _ (test E L c σ) = _; rw [h]; rfl

theorem test_and_fail (h : test E L c σ = .fail why σ₁) : test E L (.and (c :: cs)) σ = .fail why σ₁ := by show ifTrue _ (test E L c σ) = _; rw [h]; rfl

/-- "_c_ or …": the rest is asked where `c` does not hold, and else the whole holds. -/
theorem test_or_nil : test E L (.or []) σ = .ok false σ := rfl

theorem test_or_true (h : test E L c σ = .ok true σ₁) : test E L (.or (c :: cs)) σ = .ok true σ₁ := by show ifFalse _ (test E L c σ) = _; rw [h]; rfl

theorem test_or_false (h : test E L c σ = .ok false σ₁) : test E L (.or (c :: cs)) σ = test E L (.or cs) σ₁ := by show ifFalse _ (test E L c σ) = _; rw [h]; rfl

theorem test_or_fail (h : test E L c σ = .fail why σ₁) : test E L (.or (c :: cs)) σ = .fail why σ₁ := by show ifFalse _ (test E L c σ) = _; rw [h]; rfl

/-- spec 011 FR4: the condition that lowering makes of "if _c_, then _d_" holds only where `c` does not hold, or `d` does. So "Assert: If _c_, then _d_" stops a run where `c` holds and `d` does not. -/
theorem test_if_then {σ' : M.Store} : test E L (.or [.not c, d]) σ = .ok true σ' ↔ test E L c σ = .ok false σ' ∨ ∃ σ₁, test E L c σ = .ok true σ₁ ∧ test E L d σ₁ = .ok true σ' := by
  have last {σ₁ : M.Store} : test E L (.or [d]) σ₁ = test E L d σ₁ := by
    cases h : test E L d σ₁ with
    | ok b _ => cases b with
      | true => exact test_or_true h
      | false => exact test_or_false h
    | fail _ _ => exact test_or_fail h
  cases h : test E L c σ with
  | ok b σ₁ =>
    cases b with
    | true => rw [test_or_false (test_not_ok h), last]; exact ⟨fun h' => .inr ⟨σ₁, rfl, h'⟩, fun h' => h'.elim nofun fun ⟨_, e, h'⟩ => by cases e; exact h'⟩
    | false => rw [test_or_true (test_not_ok h)]; exact ⟨fun e => .inl (by cases e; rfl), fun h' => h'.elim (fun e => by cases e; rfl) fun ⟨_, e, _⟩ => by cases e⟩
  | fail why σ₁ => rw [test_or_fail (test_not_fail h)]; exact ⟨nofun, fun h' => h'.elim nofun fun ⟨_, e, _⟩ => by cases e⟩

end Ecma.Machine

namespace Ecma.Lower

/-- spec 011 FR4: lowering "if _a_, then _b_" is lowering "it is not the case that _a_, or _b_", in every algorithm. -/
theorem lowerCond_implies (c : Ctx) (a b : Notation.Cond) : lowerCond c (.implies a b) = lowerCond c (.or [.not a, b]) := by
  funext s
  simp only [lowerCond, lowerConds]

end Ecma.Lower
