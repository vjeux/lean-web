import EcmaEngine.Written

/-!
# Who changes the activations that wait (§9.4)

The code evaluation state of a suspended execution context is in the store. Only the three instructions that start, resume and suspend one write it: everything else leaves each state as it is.
-/

namespace EcmaEngine.Invariants

open Ecma Ecma.Machine Ecma.Notation EcmaEngine.ShortcutCorrect EcmaEngine.Additions

variable {M : Model} {σ σ₁ σ₂ σ' : M.Store} {cx cx' : List Ref}

/-- Every suspended execution context waits as it did, and everything is of the kind that it was. -/
structure Calm (σ σ' : M.Store) : Prop where
  waits : ∀ r, M.suspended σ' r = M.suspended σ r
  kinds : ∀ r, M.kind σ r ≠ none → M.kind σ' r = M.kind σ r

theorem Calm.refl (σ : M.Store) : Calm σ σ := ⟨fun _ => rfl, fun _ _ => rfl⟩
theorem Calm.trans (h : Calm σ σ₁) (h' : Calm σ₁ σ₂) : Calm σ σ₂ :=
  ⟨fun r => (h'.waits r).trans (h.waits r), fun r hr => (h'.kinds r (by rw [h.kinds r hr]; exact hr)).trans (h.kinds r hr)⟩

theorem Calm.of_grows (h : Grows σ σ') : Calm σ σ' := ⟨h.calm, fun _ hr => Properties.kept_kind h.keeps (there_of_kind hr)⟩

theorem calm_of {r : Ref} {c : Contents M.toSorts} (h : M.kind σ r = none → M.Same σ σ') (h' : M.kind σ r ≠ none → M.Changed σ σ' r c) (hc : c.suspended = M.suspended σ r) (hk : c.kind = M.kind σ r) : Calm σ σ' := by
  by_cases hn : M.kind σ r = none
  · exact ⟨fun s => congrArg Contents.suspended (h hn s), fun s _ => congrArg Contents.kind (h hn s)⟩
  · refine ⟨fun s => ?_, fun s _ => ?_⟩
    · show (M.contents σ' s).suspended = _
      rw [h' hn s]; split
      · next e => rw [hc, e]
      · rfl
    · show (M.contents σ' s).kind = _
      rw [h' hn s]; split
      · next e => rw [hk, e]
      · rfl

section
variable (σ) (r : Ref)
theorem setField_calm (f : Name) (v : Value M) : Calm σ (M.setField σ r f v) := calm_of (fun h => (M.laws.written_nowhere σ r h).1 f v) (M.laws.setField_eq σ r f v) rfl rfl
theorem setElems_calm (vs : List (Value M)) : Calm σ (M.setElems σ r vs) := calm_of (fun h => (M.laws.written_nowhere σ r h).2.1 vs) (M.laws.setElems_eq σ r vs) rfl rfl
theorem setElem_calm (i : Nat) (v : Value M) : Calm σ (M.setElem σ r i v) := calm_of (fun h => (M.laws.written_nowhere σ r h).2.2.2.1 i v) (M.laws.setElem_eq σ r i v) rfl rfl
theorem push_calm (v : Value M) : Calm σ (M.push σ r v) := calm_of (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.1 v) (M.laws.push_eq σ r v) rfl rfl
theorem removeFirst_calm : Calm σ (M.removeFirst σ r) := calm_of (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.1) (M.laws.removeFirst_eq σ r) rfl rfl
theorem setProp_calm (k : Key M.toSorts) (p : Property M.toSorts) : Calm σ (M.setProp σ r k p) := calm_of (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.1 k p) (M.laws.setProp_eq σ r k p) rfl rfl
theorem removeProp_calm (k : Key M.toSorts) : Calm σ (M.removeProp σ r k) := calm_of (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.2.1 k) (M.laws.removeProp_eq σ r k) rfl rfl
theorem setBinding_calm (n : M.Str) (b : Binding M.toSorts) : Calm σ (M.setBinding σ r n b) := calm_of (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.2.2.1 n b) (M.laws.setBinding_eq σ r n b) rfl rfl
theorem removeBinding_calm (n : M.Str) : Calm σ (M.removeBinding σ r n) := calm_of (fun h => (M.laws.written_nowhere σ r h).2.2.2.2.2.2.2.2.2.1 n) (M.laws.removeBinding_eq σ r n) rfl rfl
end

/-- So every step primitive keeps it, whatever it writes to which field. -/
theorem calm_written : Written (Calm (M := M)) (fun _ _ => True) True where
  refl := .refl
  trans := .trans
  grows := .of_grows
  field σ r f v _ := setField_calm σ r f v
  elems := setElems_calm
  elem := setElem_calm
  push := push_calm
  first := removeFirst_calm
  prop _ := setProp_calm
  noProp _ := removeProp_calm
  binding := setBinding_calm
  noBinding := removeBinding_calm
  own _ _ _ := trivial
  evaluation _ _ := trivial

/-- Only the one that gives an execution context a closure to start with changes what waits. -/
theorem act_calm (ha : Answers M) {a : Action} {E : Env M} {vs : List (Value M)} (h : a ≠ .setResumption) : LeavesIt Calm σ (Act.run a E vs σ cx) :=
  act_written calm_written ha (fun _ => ⟨trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ => trivial⟩) h (by unfold NamesOk; split <;> first | exact fun _ _ => trivial | trivial)

end EcmaEngine.Invariants
