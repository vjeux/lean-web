import EcmaEngine.Additions

/-!
# Evaluations, read backwards

What the parts of a list of expressions have given when the whole of it has a value. A list of arguments is no more than that, but that a local goes to a call as it is.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine EcmaEngine.ShortcutCorrect EcmaEngine.Additions

variable {M : Model} {L : Locals M} {σ σ₁ σ₂ σ' : M.Store}

theorem grows_ok {α : Type} {r : Res M α} {v : α} (h : Adds σ r) (e : r = .ok v σ') : Grows σ σ' := by subst e; exact h

theorem prependTo_ok {v : Value M} {r : Res M (List (Value M))} {vs : List (Value M)} (h : prependTo v r = .ok vs σ') : ∃ ws, r = .ok ws σ' ∧ vs = v :: ws := by
  cases r with
  | ok ws _ => cases h; exact ⟨ws, rfl, rfl⟩
  | fail _ _ => cases h

theorem andThen_ok {rest : M.Store → Res M (List (Value M))} {r : Res M (Value M)} {vs : List (Value M)} (h : andThen rest r = .ok vs σ') :
    ∃ v σ₁ ws, r = .ok v σ₁ ∧ rest σ₁ = .ok ws σ' ∧ vs = v :: ws := by
  cases r with
  | ok v σ₁ => obtain ⟨ws, h₁, h₂⟩ := prependTo_ok h; exact ⟨v, σ₁, ws, rfl, h₁, h₂⟩
  | fail _ _ => cases h

theorem evalAll_cons_ok {E : Env M} {e : Exp} {es : List Exp} {vs : List (Value M)} (h : evalAll E L (e :: es) σ = .ok vs σ') :
    ∃ v σ₁ ws, eval E L e σ = .ok v σ₁ ∧ evalAll E L es σ₁ = .ok ws σ' ∧ vs = v :: ws := by
  unfold evalAll at h; exact andThen_ok h

theorem evalAll_nil_ok {E : Env M} {vs : List (Value M)} (h : evalAll E L [] σ = .ok vs σ') : vs = [] ∧ σ' = σ := by
  unfold evalAll at h; cases h; exact ⟨rfl, rfl⟩

/-- An argument is a local as it is, or the value of an expression. -/
theorem evalArgs_cons_ok {E : Env M} {e : Exp} {es : List Exp} {vs : List (Value M)} (h : evalArgs E L (e :: es) σ = .ok vs σ') :
    ∃ v σ₁ ws, ((∃ i, e = .var i ∧ local? L i = v ∧ σ₁ = σ) ∨ (∀ i, e ≠ .var i) ∧ eval E L e σ = .ok v σ₁) ∧ evalArgs E L es σ₁ = .ok ws σ' ∧ vs = v :: ws := by
  by_cases he : ∃ i, e = .var i
  · obtain ⟨i, rfl⟩ := he
    have h : prependTo (local? L i) (evalArgs E L es σ) = .ok vs σ' := by unfold evalArgs at h; exact h
    obtain ⟨ws, h₁, h₂⟩ := prependTo_ok h
    exact ⟨_, σ, ws, .inl ⟨i, rfl, rfl, rfl⟩, h₁, h₂⟩
  · have h : andThen (evalArgs E L es) (eval E L e σ) = .ok vs σ' := by
      cases e <;> first
        | exact absurd ⟨_, rfl⟩ he
        | (unfold evalArgs at h; exact h)
    obtain ⟨v, σ₁, ws, h₀, h₁, h₂⟩ := andThen_ok h
    exact ⟨v, σ₁, ws, .inr ⟨fun i hi => he ⟨i, hi⟩, h₀⟩, h₁, h₂⟩

theorem evalArgs_nil_ok {E : Env M} {vs : List (Value M)} (h : evalArgs E L [] σ = .ok vs σ') : vs = [] ∧ σ' = σ := by
  unfold evalArgs at h; cases h; exact ⟨rfl, rfl⟩

theorem evalArgs_var_ok {E : Env M} {i : Nat} {es : List Exp} {vs : List (Value M)} (h : evalArgs E L (.var i :: es) σ = .ok vs σ') :
    ∃ ws, evalArgs E L es σ = .ok ws σ' ∧ vs = local? L i :: ws := by
  obtain ⟨v, σ₁, ws, h₀, h₁, h₂⟩ := evalArgs_cons_ok h
  rcases h₀ with ⟨j, e, hv, rfl⟩ | ⟨hn, _⟩
  · cases e; subst hv; exact ⟨ws, h₁, h₂⟩
  · exact absurd rfl (hn i)

/-- A literal that has the same value everywhere. -/
theorem evalArgs_lit_ok {E : Env M} {l : Notation.Lit} {v : Value M} (hl : ∀ σ, Prim.literal E σ l = .ok v) {es : List Exp} {vs : List (Value M)} (h : evalArgs E L (.lit l :: es) σ = .ok vs σ') :
    ∃ ws, evalArgs E L es σ = .ok ws σ' ∧ vs = v :: ws := by
  obtain ⟨w, σ₁, ws, h₀, h₁, h₂⟩ := evalArgs_cons_ok h
  rcases h₀ with ⟨j, e, _⟩ | ⟨_, h₀⟩
  · cases e
  · have h₀ : readLiteral (Prim.literal E σ l) σ = .ok w σ₁ := h₀
    rw [hl] at h₀; cases h₀; exact ⟨ws, h₁, h₂⟩

theorem eval_prim_ok {E : Env M} {p : Notation.Prim} {es : List Exp} {v : Value M} (h : eval E L (.prim p es) σ = .ok v σ') : ∃ vs σ₁, evalArgs E L es σ = .ok vs σ₁ ∧ Prim.run p E vs σ₁ = .ok v σ' := by
  unfold eval at h
  cases ha : evalArgs E L es σ with
  | ok vs σ₁ => rw [ha] at h; exact ⟨vs, σ₁, rfl, h⟩
  | fail _ _ => rw [ha] at h; cases h

end EcmaEngine.Invariants
