import Ecma.Laws

/-!
# A state that can be computed again

A run is a function of its start and of the choices that it takes. So its state can be let go of in part and computed again if that part is asked
for after all: `Again` has a state together with where it began and all that was done to it since, and the proof that this gives the state.

`Again.forget` lets a model drop what cannot be reached any more (`Ops.forget`). The state is equal to the one before, so nothing that a run
does later can tell (`forget_state`).
-/

namespace Ecma.Machine

/-- A state, and how to compute it again: the changes that lead to it from `start`, the last one first. They are functions, so they don't keep
the states between them in memory. -/
structure Again (α : Type) where
  state : α
  start : α
  changes : List (α → α)
  eq : changes.foldr (fun f a => f a) start = state

namespace Again

variable {α β γ : Type}

/-- A state that is kept as it is. -/
def of (a : α) : Again α := { state := a, start := a, changes := [], eq := rfl }

/-- One change more, which also gives something else. `f` makes it. When the state is computed again, `g` makes the same one from what `says` takes of the rest: that, and what `g` has itself, stays in memory as
long as the run does. -/
@[noinline] def runAs {κ : Type} (x : Again α) (f : α → β × α) (says : β → κ) (g : κ → α → α) (h : ∀ a, (f a).2 = g (says (f a).1) a) : β × Again α :=
  match x with
  | { state, start, changes, eq } => match hf : f state with
    | (b, state') =>
      (b, { state := state', start, changes := g (says b) :: changes, eq := by have := h state; rw [hf] at this; rw [List.foldr_cons, eq]; exact this.symm })

/-- One change more, which also gives something else. -/
def run (x : Again α) (f : α → β × α) : β × Again α := x.runAs f (fun _ => ()) (fun _ a => (f a).2) fun _ => rfl

/-- The state, computed again. `watch` sees that it is, and changes nothing. -/
def again (watch : (Unit → α) → Unit → α) (start : α) (changes : List (α → α)) : Thunk α :=
  ⟨watch fun _ => changes.foldr (fun f a => f a) start⟩

variable {M : Model}

/-- The state with its store reduced to what can be reached from `roots`, and how much that is (`Ops.forget`). -/
def forget (store : α → M.Store) (withStore : α → M.Store → α) (h : ∀ a, withStore a (store a) = a)
    (watch : (Unit → α) → Unit → α) (hw : ∀ f, watch f = f) (look : γ → Value M → List Ref → γ × List Ref) (been : γ) (roots : List Ref)
    (x : Again α) : (γ × Nat) × Again α :=
  match x with
  | { state, start, changes, eq } =>
    match hf : M.forget look been (store state) ((again watch start changes).map store) roots with
    | (looked, σ) =>
      have same : ((again watch start changes).map store).get = store state := by
        show store (watch _ ()) = _
        rw [hw, eq]
      have hσ : σ = store state := (congrArg Prod.snd hf).symm.trans (M.laws.forget_eq _ _ _ _ roots same)
      (looked, { state := withStore state σ, start, changes, eq := by rw [hσ, h, eq] })

/-- spec 011 FR15, spec 002 FR3: nothing changes when a run lets go of what it can't reach. -/
theorem forget_state {store : α → M.Store} {withStore : α → M.Store → α} {h : ∀ a, withStore a (store a) = a}
    {watch : (Unit → α) → Unit → α} {hw : ∀ f, watch f = f} {look : γ → Value M → List Ref → γ × List Ref} {been : γ} {roots : List Ref}
    {x : Again α} : (x.forget store withStore h watch hw look been roots).2.state = x.state :=
  let y := x.forget store withStore h watch hw look been roots
  have : y.2.start = x.start ∧ y.2.changes = x.changes := ⟨rfl, rfl⟩
  y.2.eq.symm.trans (by rw [this.1, this.2]; exact x.eq)

end Again
end Ecma.Machine
