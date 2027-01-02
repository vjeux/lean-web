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

/-- There is a value for each argument. -/
theorem evalArgs_length {E : Env M} : ∀ {es : List Exp} {vs : List (Value M)} {σ σ' : M.Store}, evalArgs E L es σ = .ok vs σ' → vs.length = es.length
  | [], _, _, _, h => by obtain ⟨rfl, _⟩ := evalArgs_nil_ok h; rfl
  | e :: es, _, _, _, h => by
    obtain ⟨v, σ₁, ws, _, h₁, rfl⟩ := evalArgs_cons_ok h
    rw [List.length_cons, List.length_cons, evalArgs_length h₁]

/-- A first parameter that is required has the first argument, as it is. -/
theorem bind_first {ps : List Notation.ParamMode} {lenient : Bool} {v : Value M} {args ws : List (Value M)} (h : bindArgs lenient (.required :: ps) (v :: args) σ = .ok ws σ') {size : Nat} :
    local? (initialLocals ws size) 0 = v := by
  have h : prependTo v (bindArgs lenient ps args σ) = .ok ws σ' := by unfold bindArgs at h; exact h
  obtain ⟨ws, _, rfl⟩ := prependTo_ok h
  rfl

/-- A Completion Record that is written out has the type that stands there. -/
theorem completion_record_ok {E : Env M} {L : Locals M} {σ σ' : M.Store} {schema t : Name} {fs : List Name} {vs : List Exp} {v : Value M} (hs : Nat.beq schema n%"Completion Record" = true)
    (he : Machine.eval E L (.record schema (n%"Type" :: fs) (.lit (.enum t) :: vs)) σ = .ok v σ') : ∃ x y, v = .completion t x y := by
  have he : makeRecord schema (n%"Type" :: fs) (evalAll E L (.lit (.enum t) :: vs) σ) = .ok v σ' := by unfold eval at he; exact he
  cases hv : evalAll E L (.lit (.enum t) :: vs) σ with
  | fail _ _ => rw [hv] at he; cases he
  | ok us σ₁ =>
    rw [hv] at he
    obtain ⟨u, σ₂, us', h₁, h₂, rfl⟩ := evalAll_cons_ok hv
    have h₁ : u = .enum t := by cases h₁; rfl
    subst h₁
    unfold makeRecord at he
    rw [hs] at he
    replace he : makeCompletion ((n%"Type", .enum t) :: fs.zip us') σ₁ = .ok v σ' := he
    unfold makeCompletion at he
    rw [show find? n%"Type" ((n%"Type", (.enum t : Value M)) :: fs.zip us') = some (.enum t) from by unfold find?; rw [Nat.beq_refl]] at he
    split at he
    · cases he
    · next h₁ _ _ => cases h₁; cases he; exact ⟨_, _, rfl⟩
    · cases he

/-- Parameters that are all required have the arguments, as they are. -/
theorem bind_exact : ∀ {ps : List Notation.ParamMode} {vs ws : List (Value M)} {σ σ' : M.Store}, ps.all (· == .required) = true → bindArgs false ps vs σ = .ok ws σ' → ws = vs ∧ σ' = σ
  | [], [], _, _, _, _, h => by unfold bindArgs at h; cases h; exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, _, _, h => by unfold bindArgs at h; cases h
  | p :: ps, vs, ws, _, _, hp, h => by
    rw [List.all_cons, Bool.and_eq_true] at hp
    obtain rfl : p = .required := eq_of_beq hp.1
    cases vs with
    | nil => unfold bindArgs at h; cases h
    | cons v vs =>
      unfold bindArgs at h
      obtain ⟨us, h', rfl⟩ := prependTo_ok h
      obtain ⟨rfl, rfl⟩ := bind_exact hp.2 h'
      exact ⟨rfl, rfl⟩

end EcmaEngine.Invariants
