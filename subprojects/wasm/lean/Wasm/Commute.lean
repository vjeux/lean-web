import Wasm.Chains
import Wasm.Substitution

/-!
# Closing and unrolling commute

Whether the indices of a defined type are replaced first and it is unrolled then, or the other way round, the result is the same (`unrolldt_subst`). So two types with one closure have the same shape, and
supertypes with the same closures (spec 016 FR9).
-/

namespace Wasm.Types

/-- What unrolling puts in the place of the recursive indices of a type with `n` definitions. -/
def unrolling (rt : RecType) (n : Nat) : Subst := look (recs n) (defs rt n)

theorem unrolling_rec (rt : RecType) (n j : Nat) : unrolling rt n (.REC j) = if j < n then .DEF rt j else .REC j := by
  simp only [unrolling, look, recs, defs, subst_typevar_recs, List.mem_range, Option.getD_some]

theorem unrolling_idx (rt : RecType) (n : Nat) (x : TypeIdx) : unrolling rt n (.IDX x) = .IDX x := by
  simp only [unrolling, look, recs, defs, subst_typevar_idx, Option.getD_some]

theorem unrolling_apart (rt : RecType) (n : Nat) : (unrolling rt n).IsApart := fun x j => by simp [unrolling_idx]

theorem unrolling_inner (rt : RecType) (n : Nat) : (unrolling rt n).inner = TypeVar.toTypeUse := by
  funext tv; cases tv <;> simp [Subst.inner, unrolling_idx, TypeVar.toTypeUse]

/-- `unrolldt_eq` with a function for the substitution. -/
theorem unrolldt_map (sts : List SubType) (i : Nat) : Spec.unrolldt ⟨.REC sts, i⟩ = sts[i]?.map (·.subst (unrolling (.REC sts) sts.length)) := by
  rw [unrolldt_eq]
  cases sts[i]? with
  | none => rfl
  | some st => exact subst_subtype_eq st (recs_length _ _)

/-- spec 016 FR9: substituting for the indices of types and unrolling commute, where recursive indices stay and none comes in. -/
theorem unrolldt_subst (d : DefType) {τ : Subst} (apart : τ.IsApart) (stays : ∀ j, τ (.REC j) = .REC j) : Spec.unrolldt (d.subst τ) = (Spec.unrolldt d).map (·.subst τ) := by
  obtain ⟨⟨sts⟩, i⟩ := d
  simp only [DefType.subst, RecType.subst, subtypesSubst_eq, unrolldt_map, List.getElem?_map, Option.map_map, List.length_map]
  congr 1
  funext st
  simp only [Function.comp, SubType.subst_subst st apart.inner, SubType.subst_subst st (unrolling_apart _ _)]
  congr 1
  funext tv
  cases tv with
  | REC j =>
    simp only [Subst.andThen, Subst.inner, TypeUse.subst, unrolling_rec]
    split
    · simp only [TypeUse.subst, RecType.subst, subtypesSubst_eq]
    · simp only [TypeUse.subst, stays]
  | IDX x =>
    simp only [Subst.andThen, Subst.inner, unrolling_idx, TypeUse.subst]
    cases e : τ (.IDX x) with
    | IDX y => exact unrolling_idx _ _ _
    | REC j => exact absurd e (apart x j)
    | DEF rt j => 
      obtain ⟨own⟩ := rt
      simp only [TypeUse.subst, RecType.subst, unrolling_inner, subtypesSubst_id]

theorem shapeOf_subst (ct : CompType) (σ : Subst) : shapeOf (ct.subst σ) = shapeOf ct := by cases ct <;> rfl

end Wasm.Types
