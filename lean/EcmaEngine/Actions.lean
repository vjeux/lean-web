import EcmaEngine.Firm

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

/-- The step primitives that change what the invariants speak of, or what an object does when it is asked. -/
def isGuardedAction : Action → Bool
  | .createDataProperty | .createAccessorProperty | .replaceWithAccessor | .replaceWithData | .setAttributes | .removeOwnProperty | .setInternalMethod | .setMethodsOf | .createIntrinsics => true
  | _ => false

theorem replace_leaves {E : Env M} {vs : List (Value M)} : Leaves P σ (Act.replace E vs σ cx) := by
  have at_ {v : Value M} {r : Ref} {more : List (Value M)} : ∀ {found : Option Nat} {σ₁ : M.Store},
      (match more with | [] => positionOf v r 0 σ | _ :: _ => (positionIn (isSameByValue v) 0 (M.elems σ r), σ)) = (found, σ₁) → σ₁ = σ := by
    intro found σ₁ h
    cases more with
    | nil => exact (congrArg Prod.snd h).symm
    | cons _ _ => exact (congrArg Prod.snd h).symm
  unfold Act.replace
  split
  · split
    · next h => rw [at_ h]; exact setElem_stays σ _ _ _
    · next h => rw [at_ h]; exact .refl σ
  · trivial

theorem storeElems_stays (r : Ref) : ∀ (i : Nat) (vs : List (Value M)) (σ : M.Store), Stays P σ (Memory.storeElems r i vs σ)
  | _, [], σ => .refl σ
  | i, v :: vs, σ => (setElem_stays σ r i v).trans (storeElems_stays r (i + 1) vs _)

theorem writeBytes_stays (r writes : Ref) (e : Memory.Access) (seen : List Nat) : ∀ (n i : Nat) (σ σ' : M.Store), Memory.writeBytes r writes e seen n i σ = some σ' → Stays P σ σ'
  | 0, _, σ, σ', h => by cases h; exact .refl σ
  | n + 1, i, σ, σ', h => by
    unfold Memory.writeBytes at h
    split at h
    · exact (setElem_stays σ _ _ _).trans (writeBytes_stays r writes e seen n (i + 1) _ σ' h)
    · cases h

theorem add_stays {record events e : Ref} (h : Memory.add record events e σ = .ok σ') : Stays P σ σ' := by
  have first : Stays P σ (M.push (M.setField (M.setField σ e n%"Index" (M.field σ record n%"Index")) e n%"Position" (Prim.nat (M.length (M.setField σ e n%"Index" (M.field σ record n%"Index")) events))) events (.record e)) :=
    ((setField_stays (by decide)).trans (setField_stays (by decide))).trans (push_stays _ _ _)
  have last (σ : M.Store) (seen : List Nat) : Stays P σ (M.setField (M.setField σ e n%"Seen" (Memory.seenVal seen)) record n%"Seen" (Memory.seenVal seen)) :=
    (setField_stays (by decide)).trans (setField_stays (by decide))
  unfold Memory.add at h
  simp only at h
  split at h
  · split at h
    · split at h
      · cases h
      · cases h
      · split at h
        · cases h; exact first.trans (last _ _)
        · split at h
          · cases h; exact first.trans (((writeBytes_stays _ _ _ _ _ _ _ _ (by assumption)).trans (storeElems_stays _ _ _ _)).trans (last _ _))
          · cases h; exact first.trans ((writeBytes_stays _ _ _ _ _ _ _ _ (by assumption)).trans (last _ _))
          · cases h
          · cases h
    · cases h
  · cases h; exact first.trans (last _ _)

/-- A collection empties fields that no invariant speaks of. -/
theorem emptyField_stays {p : Ref} {f : Name} (h : isGuarded f = false) : Stays P σ (Garbage.emptyField p f σ) := by
  unfold Garbage.emptyField
  split <;> first | exact .refl σ | exact setField_stays h

theorem emptyEntries_stays {isTaken : Value M → Bool} : ∀ (ps : List Ref) (σ : M.Store), Stays P σ (Garbage.emptyEntries isTaken ps σ)
  | [], σ => .refl σ
  | p :: ps, σ => by
    unfold Garbage.emptyEntries
    refine .trans ?_ (emptyEntries_stays ps _)
    split
    · exact (emptyField_stays (by decide)).trans (emptyField_stays (by decide))
    · exact .refl σ

theorem take_stays {isTaken : Value M → Bool} : ∀ (rs : List Ref) (σ : M.Store), Stays P σ (Garbage.take isTaken rs σ)
  | [], σ => .refl σ
  | r :: rs, σ => by
    have target : Stays P σ (Garbage.emptyTarget isTaken r σ) := by
      unfold Garbage.emptyTarget; split <;> first | exact emptyField_stays (by decide) | exact .refl σ
    have set (σ : M.Store) : Stays P σ (Garbage.emptySet isTaken r σ) := by
      unfold Garbage.emptySet; split
      · split <;> first | exact setElems_stays σ _ _ | exact .refl σ
      · exact .refl σ
    exact ((target.trans (set _)).trans (emptyEntries_stays _ _)).trans (take_stays rs _)

theorem takeGarbage_leaves {E : Env M} {vs : List (Value M)} : Leaves P σ (Act.takeGarbage E vs σ cx) := by
  unfold Act.takeGarbage
  split
  · split
    · next h =>
      unfold Garbage.collect at h
      cases ht : Garbage.together _ σ _ _ with
      | none => rw [ht] at h; cases h
      | some t => rw [ht] at h; cases h; exact (take_stays _ σ).trans (setElems_stays _ _ _)
    · trivial
  · trivial

theorem forgetDepth_stays : Stays P σ (Act.forgetDepth σ cx) := by
  unfold Act.forgetDepth; split <;> first | exact setField_stays (by decide) | exact .refl σ

/-- Names that a step gives by value, for a component of an execution context or a field that it sets or removes: none of them is one that the invariants speak of. -/
def namesNothingGuarded : Action → List (Value M) → Prop
  | .setFieldNamed, [_, n, _] => ∀ f, Prim.fieldName n = some f → isGuarded f = false
  | .removeField, [_, .enum f] => isGuarded f = false
  | .setComponent, [_, .enum f, _] => isGuarded f = false
  | _, _ => True

/-- The numbers that are names of an Evaluation that was replaced are none of the two. -/
theorem evaluationOf_unguarded (n : ParseNode) : isGuarded (evaluationOf n) = false := by
  unfold isGuarded evaluationOf
  have h (g : Name) (hg : g < 2 ^ 136) : Nat.beq (n%"Evaluation" * 2 ^ 64 + n.id) g = false := by
    rw [← Bool.not_eq_true, Nat.beq_eq]
    intro e
    have : (n%"Evaluation" : Nat) * 2 ^ 64 ≤ g := e ▸ Nat.le_add_right _ _
    exact absurd (Nat.lt_of_le_of_lt this hg) (by decide)
  repeat rw [h _ (by decide)]
  rfl

/-- Every step primitive but the guarded ones keeps what the invariants speak of. -/
theorem act_leaves {a : Action} {E : Env M} {vs : List (Value M)} (h : isGuardedAction a = false) (hn : namesNothingGuarded a vs) : Leaves P σ (Act.run a E vs σ cx) := by
  cases a
  case replace => exact replace_leaves (E := E)
  case takeGarbage => exact takeGarbage_leaves (E := E)
  all_goals first | (cases h; done) | skip
  case setFieldNamed =>
    show Leaves P σ (Act.setFieldNamed E vs σ cx)
    unfold Act.setFieldNamed
    split
    · split
      · next hf => exact setField_stays (hn _ hf)
      · next hf => split <;> first | trivial | exact setField_stays (hn _ hf)
      · trivial
    · trivial
  case removeField => show Leaves P σ (Act.removeField E vs σ cx); unfold Act.removeField; split <;> first | trivial | exact setField_stays hn
  case setComponent => show Leaves P σ (Act.setComponent E vs σ cx); unfold Act.setComponent; split <;> first | trivial | exact setField_stays hn
  case replaceEvaluation => show Leaves P σ (Act.replaceEvaluation E vs σ cx); unfold Act.replaceEvaluation; split <;> first | trivial | exact setField_stays (evaluationOf_unguarded _)
  case addEvent =>
    show Leaves P σ (Act.addEvent E vs σ cx)
    unfold Act.addEvent
    split
    · split
      · next h => exact add_stays h
      · trivial
    · trivial
  case setResumption =>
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
  all_goals
    (show Leaves P σ ((Act.run _) E vs σ cx)
     unfold Act.run
     simp only
     first
       | (unfold Act.append Act.badArgs; split <;> first | trivial | exact push_stays σ _ _)
       | (unfold Act.appendAll Act.badArgs; split <;> first | trivial | exact setElems_stays σ _ _)
       | (unfold Act.prepend Act.badArgs; split <;> first | trivial | exact setElems_stays σ _ _)
       | (unfold Act.remove Act.badArgs; split <;> first | trivial | exact setElems_stays σ _ _)
       | (unfold Act.removeFirst Act.badArgs; split <;> first | trivial | (split <;> first | trivial | exact removeFirst_stays σ _))
       | (unfold Act.removeLast Act.badArgs; split <;> first | trivial | (split <;> first | trivial | exact setElems_stays σ _ _))
       | (unfold Act.insertAt Act.badArgs; split <;> first | trivial | (split <;> first | trivial | exact setElems_stays σ _ _))
       | (unfold Act.sortByKey Act.badArgs; split <;> first | trivial | (split <;> first | trivial | exact setElems_stays σ _ _))
       | (unfold Act.setOrdinaryMethods Act.badArgs; split <;> first | trivial | exact .refl σ)
       | (unfold Act.createMutable Act.badArgs; split <;> first | trivial | exact setBinding_stays σ _ _ _)
       | (unfold Act.createImmutable Act.badArgs; split <;> first | trivial | exact setBinding_stays σ _ _ _)
       | (unfold Act.setBoundValue Act.badArgs; split <;> first | trivial | (split <;> first | trivial | exact setBinding_stays σ _ _ _))
       | (unfold Act.recordInitialized Act.badArgs; split <;> first | trivial | (split <;> first | trivial | exact .refl σ))
       | (unfold Act.removeBinding Act.badArgs; split <;> first | trivial | exact removeBinding_stays σ _ _)
       | (unfold Act.createIndirect Act.badArgs; split <;> first | trivial | exact setBinding_stays σ _ _ _)
       | (unfold Act.pushContext Act.badArgs; split <;> first | trivial | (split <;> first | exact setField_stays (by decide) | exact .refl σ))
       | (unfold Act.restoreContext Act.badArgs; split <;> first | trivial | (split <;> first | trivial | exact forgetDepth_stays))
       | (unfold Act.removeContext Act.badArgs; split <;> first | trivial | (split <;> first | trivial | exact forgetDepth_stays))
       | (unfold Act.suspend Act.badArgs; split <;> first | trivial | exact .refl σ)
       | (unfold Act.initializeContext Act.badArgs; split <;> first | trivial | exact .refl σ)
       | (unfold Act.resumeTopContext; split <;> first | trivial | exact .refl σ)
       | (unfold Act.discardResources Act.badArgs; split <;> first | trivial | exact .refl σ | exact (setField_stays (by decide)).trans (setField_stays (by decide)))
       | (unfold Act.zeroBytes Act.badArgs; split <;> first | trivial | exact setElems_stays σ _ _)
       | (unfold Act.storeBytes Act.badArgs; split <;> first | trivial | (split <;> first | trivial | exact storeElems_stays _ _ _ σ))
       | (unfold Act.addSynchronization Act.badArgs; split <;> first | trivial | (split <;> first | trivial | exact (setField_stays (by decide)).trans (push_stays _ _ _)))
       | trivial)

end EcmaEngine.Invariants
