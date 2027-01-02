import EcmaEngine.Written

/-!
# What the steps that change something keep (§6.1.7.3)

Every step primitive (`Ecma.Machine.Act`) keeps what the invariants speak of, but for those that `isGuardedAction` names: they create, change and remove properties, and give an object its internal
methods. What these need is in the theorems about them.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine Ecma.Notation EcmaEngine.ShortcutCorrect EcmaEngine.Additions

variable {M : Model} {P : Machine.Program} {σ σ₁ σ₂ σ' : M.Store} {cx cx' : List Ref}

/-- What a step leaves has all that the invariants speak of. -/
def Leaves (P : Machine.Program) (σ : M.Store) : Acted M → Prop
  | .ok σ' _ => Stays P σ σ'
  | .fail .. => True

/-- Writes to fields that no invariant speaks of keep what they speak of, and so does everything but a write to a property. -/
theorem stays_written : Written (Stays (M := M) P) (fun f _ => isGuarded f = false) False where
  refl := .refl
  trans := .trans
  grows := .of_grows
  field _ _ _ _ h := setField_stays h
  elems := setElems_stays
  elem := setElem_stays
  push := push_stays
  first := removeFirst_stays
  prop := False.elim
  noProp := False.elim
  binding := setBinding_stays
  noBinding := removeBinding_stays
  own f h _ := (show ∀ f ∈ ownFields, isGuarded f = false by decide) f h
  evaluation n _ := by unfold isGuarded isFirm isSeating isBuffering; repeat rw [evaluationOf_beq n (by decide)]
                       rfl

/-- Names that a step gives by value, for a component of an execution context or a field that it sets or removes: none of them is one that the invariants speak of. -/
def namesNothingGuarded : Action → List (Value M) → Prop
  | .setFieldNamed, [_, n, _] => ∀ f, Prim.fieldName n = some f → isGuarded f = false
  | .removeField, [_, .enum f] => isGuarded f = false
  | .setComponent, [_, .enum f, _] => isGuarded f = false
  | _, _ => True

/-- Every step primitive but the guarded ones keeps what the invariants speak of. -/
theorem act_leaves (ha : Answers M) {a : Action} {E : Env M} {vs : List (Value M)} (h : isGuardedAction a = false) (hn : namesNothingGuarded a vs) : Leaves P σ (Act.run a E vs σ cx) := by
  by_cases hr : a = .setResumption
  · subst hr
    show Leaves P σ (Act.setResumption E vs σ cx)
    unfold Act.setResumption
    split
    · next c b captured =>
      split
      · next q _ _ =>
        have h := bindArgs_adds (lenient := false) q.params captured σ
        revert h
        cases bindArgs false q.params captured σ with
        | fail _ _ => intro; trivial
        | ok vs σ₁ => intro h; exact (Stays.of_grows h).trans (setSuspended_stays _ _ _)
      · trivial
    · trivial
  · have names : NamesOk (fun f _ => isGuarded f = false) a vs := by
      unfold NamesOk
      split <;> first | exact hn | trivial | (cases h; done)
    have := act_written (stays_written (P := P)) ha (E := E) (fun e => nomatch h.symm.trans e) (σ := σ) (cx := cx) hr names
    unfold LeavesIt at this
    unfold Leaves
    split <;> first | trivial | (next e => rw [e] at this; exact this)

end EcmaEngine.Invariants
