import Wasm.Gen.ValidationSubtyping

/-!
# Unrolled types

What a recursive type has in it is found by putting its definitions in the place of its recursive indices (`Spec.unrolldt`). That always has a result, leaves the types inside
of it that have a recursive type of their own as they are, and never changes a structure into a function (spec 016 FR9).
-/

namespace Wasm.Types

/-! ## Substituting has a result -/

theorem subst_typevar_isSome (tv : TypeVar) : (tvs : List TypeVar) → (tus : List TypeUse) → tvs.length = tus.length → ∃ tu, Spec.subst_typevar tv tvs tus = some tu
  | [], [], _ => ⟨_, rfl⟩
  | v :: tvs, u :: tus, h => by
    unfold Spec.subst_typevar
    split
    · exact ⟨_, rfl⟩
    · exact subst_typevar_isSome tv tvs tus (by simpa using h)
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem minus_recs_isSome : (tvs : List TypeVar) → (tus : List TypeUse) → tvs.length = tus.length → ∃ v, Spec.minus_recs tvs tus = some v ∧ v.1.length = v.2.length
  | [], [], _ => ⟨_, rfl, rfl⟩
  | .REC _ :: tvs, _ :: tus, h => by
    obtain ⟨v, e, l⟩ := minus_recs_isSome tvs tus (by simpa using h)
    exact ⟨v, by simpa [Spec.minus_recs] using e, l⟩
  | .IDX x :: tvs, u :: tus, h => by
    obtain ⟨v, e, l⟩ := minus_recs_isSome tvs tus (by simpa using h)
    exact ⟨(.IDX x :: v.1, u :: v.2), by simp [Spec.minus_recs, e], by simp [l]⟩
  | [], _ :: _, h | _ :: _, [], h => by simp at h

mutual
theorem subst_typeuse_isSome : (x : TypeUse) → (tvs : List TypeVar) → (tus : List TypeUse) → tvs.length = tus.length → ∃ y, Spec.subst_typeuse x tvs tus = some y
  | .IDX _, tvs, tus, h | .REC _, tvs, tus, h => by simpa only [Spec.subst_typeuse] using subst_typevar_isSome _ tvs tus h
  | .DEF rt _, tvs, tus, h => by
    obtain ⟨y, e⟩ := subst_rectype_isSome rt tvs tus h
    simp [Spec.subst_typeuse, e]
theorem subst_heaptype_isSome : (x : HeapType) → (tvs : List TypeVar) → (tus : List TypeUse) → tvs.length = tus.length → ∃ y, Spec.subst_heaptype x tvs tus = some y
  | .IDX i, tvs, tus, h => by
    obtain ⟨y, e⟩ := subst_typevar_isSome (.IDX i) tvs tus h
    simp [Spec.subst_heaptype, e]
  | .REC i, tvs, tus, h => by
    obtain ⟨y, e⟩ := subst_typevar_isSome (.REC i) tvs tus h
    simp [Spec.subst_heaptype, e]
  | .DEF rt _, tvs, tus, h => by
    obtain ⟨y, e⟩ := subst_rectype_isSome rt tvs tus h
    simp [Spec.subst_heaptype, e]
  | .ANY, _, _, _ | .EQ, _, _, _ | .I31, _, _, _ | .STRUCT, _, _, _ | .ARRAY, _, _, _ | .NONE, _, _, _ | .FUNC, _, _, _ | .NOFUNC, _, _, _ | .EXN, _, _, _ | .NOEXN, _, _, _
  | .EXTERN, _, _, _ | .NOEXTERN, _, _, _ | .BOT, _, _, _ => ⟨_, rfl⟩
theorem subst_valtype_isSome : (x : ValType) → (tvs : List TypeVar) → (tus : List TypeUse) → tvs.length = tus.length → ∃ y, Spec.subst_valtype x tvs tus = some y
  | .REF _ ht, tvs, tus, h => by
    obtain ⟨y, e⟩ := subst_heaptype_isSome ht tvs tus h
    simp [Spec.subst_valtype, e]
  | .I32, _, _, _ | .I64, _, _, _ | .F32, _, _, _ | .F64, _, _, _ | .V128, _, _, _ | .BOT, _, _, _ => ⟨_, rfl⟩
theorem subst_storagetype_isSome : (x : StorageType) → (tvs : List TypeVar) → (tus : List TypeUse) → tvs.length = tus.length → ∃ y, Spec.subst_storagetype x tvs tus = some y
  | .REF _ ht, tvs, tus, h => by
    obtain ⟨y, e⟩ := subst_heaptype_isSome ht tvs tus h
    simp [Spec.subst_storagetype, e]
  | .I32, _, _, _ | .I64, _, _, _ | .F32, _, _, _ | .F64, _, _, _ | .V128, _, _, _ | .BOT, _, _, _ | .I8, _, _, _ | .I16, _, _, _ => ⟨_, rfl⟩
theorem subst_fieldtype_isSome : (x : FieldType) → (tvs : List TypeVar) → (tus : List TypeUse) → tvs.length = tus.length → ∃ y, Spec.subst_fieldtype x tvs tus = some y
  | .mk _ zt, tvs, tus, h => by
    obtain ⟨y, e⟩ := subst_storagetype_isSome zt tvs tus h
    simp [Spec.subst_fieldtype, e]
theorem subst_comptype_isSome : (x : CompType) → (tvs : List TypeVar) → (tus : List TypeUse) → tvs.length = tus.length → ∃ y, Spec.subst_comptype x tvs tus = some y
  | .STRUCT fts, tvs, tus, h => by
    obtain ⟨y, e⟩ := subst_fieldtype_each_isSome fts tvs tus h
    simp [Spec.subst_comptype, e]
  | .ARRAY ft, tvs, tus, h => by
    obtain ⟨y, e⟩ := subst_fieldtype_isSome ft tvs tus h
    simp [Spec.subst_comptype, e]
  | .FUNC ts us, tvs, tus, h => by
    obtain ⟨y, e⟩ := subst_valtype_each_isSome ts tvs tus h
    obtain ⟨z, f⟩ := subst_valtype_each_isSome us tvs tus h
    simp [Spec.subst_comptype, e, f]
theorem subst_subtype_isSome : (x : SubType) → (tvs : List TypeVar) → (tus : List TypeUse) → tvs.length = tus.length → ∃ y, Spec.subst_subtype x tvs tus = some y
  | .SUB _ us ct, tvs, tus, h => by
    obtain ⟨y, e⟩ := subst_typeuse_each_isSome us tvs tus h
    obtain ⟨z, f⟩ := subst_comptype_isSome ct tvs tus h
    simp [Spec.subst_subtype, e, f]
theorem subst_rectype_isSome : (x : RecType) → (tvs : List TypeVar) → (tus : List TypeUse) → tvs.length = tus.length → ∃ y, Spec.subst_rectype x tvs tus = some y
  | .REC sts, tvs, tus, h => by
    obtain ⟨v, e, l⟩ := minus_recs_isSome tvs tus h
    obtain ⟨y, f⟩ := subst_subtype_each_isSome sts v.1 v.2 l
    simp [Spec.subst_rectype, e, f]
theorem subst_fieldtype_each_isSome : (xs : List FieldType) → (tvs : List TypeVar) → (tus : List TypeUse) → tvs.length = tus.length → ∃ y, Spec.subst_fieldtype_each xs tvs tus = some y
  | [], _, _, _ => ⟨_, rfl⟩
  | x :: xs, tvs, tus, h => by
    obtain ⟨y, e⟩ := subst_fieldtype_isSome x tvs tus h
    obtain ⟨z, f⟩ := subst_fieldtype_each_isSome xs tvs tus h
    exact ⟨y :: z, by simp only [Spec.subst_fieldtype_each, e, f, Option.bind_some]⟩
theorem subst_subtype_each_isSome : (xs : List SubType) → (tvs : List TypeVar) → (tus : List TypeUse) → tvs.length = tus.length → ∃ y, Spec.subst_subtype_each xs tvs tus = some y
  | [], _, _, _ => ⟨_, rfl⟩
  | x :: xs, tvs, tus, h => by
    obtain ⟨y, e⟩ := subst_subtype_isSome x tvs tus h
    obtain ⟨z, f⟩ := subst_subtype_each_isSome xs tvs tus h
    exact ⟨y :: z, by simp only [Spec.subst_subtype_each, e, f, Option.bind_some]⟩
theorem subst_typeuse_each_isSome : (xs : List TypeUse) → (tvs : List TypeVar) → (tus : List TypeUse) → tvs.length = tus.length → ∃ y, Spec.subst_typeuse_each xs tvs tus = some y
  | [], _, _, _ => ⟨_, rfl⟩
  | x :: xs, tvs, tus, h => by
    obtain ⟨y, e⟩ := subst_typeuse_isSome x tvs tus h
    obtain ⟨z, f⟩ := subst_typeuse_each_isSome xs tvs tus h
    exact ⟨y :: z, by simp only [Spec.subst_typeuse_each, e, f, Option.bind_some]⟩
theorem subst_valtype_each_isSome : (xs : List ValType) → (tvs : List TypeVar) → (tus : List TypeUse) → tvs.length = tus.length → ∃ y, Spec.subst_valtype_each xs tvs tus = some y
  | [], _, _, _ => ⟨_, rfl⟩
  | x :: xs, tvs, tus, h => by
    obtain ⟨y, e⟩ := subst_valtype_isSome x tvs tus h
    obtain ⟨z, f⟩ := subst_valtype_each_isSome xs tvs tus h
    exact ⟨y :: z, by simp only [Spec.subst_valtype_each, e, f, Option.bind_some]⟩
end

/-! ## Without variables nothing changes -/

mutual
theorem subst_typeuse_nil : (x : TypeUse) → Spec.subst_typeuse x [] [] = some x
  | .IDX _ | .REC _ => rfl
  | .DEF rt _ => by simp only [Spec.subst_typeuse, subst_rectype_nil rt, Option.bind_eq_bind, Option.bind_some, DefType.toTypeUse]
theorem subst_heaptype_nil : (x : HeapType) → Spec.subst_heaptype x [] [] = some x
  | .DEF rt _ => by simp only [Spec.subst_heaptype, subst_rectype_nil rt, Option.bind_eq_bind, Option.bind_some, DefType.toHeapType]
  | .IDX _ | .REC _ | .ANY | .EQ | .I31 | .STRUCT | .ARRAY | .NONE | .FUNC | .NOFUNC | .EXN | .NOEXN | .EXTERN | .NOEXTERN | .BOT => rfl
theorem subst_valtype_nil : (x : ValType) → Spec.subst_valtype x [] [] = some x
  | .REF _ ht => by simp only [Spec.subst_valtype, subst_heaptype_nil ht, Option.bind_eq_bind, Option.bind_some, RefType.toValType]
  | .I32 | .I64 | .F32 | .F64 | .V128 | .BOT => rfl
theorem subst_storagetype_nil : (x : StorageType) → Spec.subst_storagetype x [] [] = some x
  | .REF _ ht => by simp only [Spec.subst_storagetype, subst_heaptype_nil ht, Option.bind_eq_bind, Option.bind_some, RefType.toValType, ValType.toStorageType]
  | .I32 | .I64 | .F32 | .F64 | .V128 | .BOT | .I8 | .I16 => rfl
theorem subst_fieldtype_nil : (x : FieldType) → Spec.subst_fieldtype x [] [] = some x
  | .mk _ zt => by simp only [Spec.subst_fieldtype, subst_storagetype_nil zt, Option.bind_eq_bind, Option.bind_some]
theorem subst_comptype_nil : (x : CompType) → Spec.subst_comptype x [] [] = some x
  | .STRUCT fts => by simp only [Spec.subst_comptype, subst_fieldtype_each_nil fts, Option.bind_eq_bind, Option.bind_some]
  | .ARRAY ft => by simp only [Spec.subst_comptype, subst_fieldtype_nil ft, Option.bind_eq_bind, Option.bind_some]
  | .FUNC ts us => by simp only [Spec.subst_comptype, subst_valtype_each_nil ts, subst_valtype_each_nil us, Option.bind_eq_bind, Option.bind_some]
theorem subst_subtype_nil : (x : SubType) → Spec.subst_subtype x [] [] = some x
  | .SUB _ us ct => by simp only [Spec.subst_subtype, subst_typeuse_each_nil us, subst_comptype_nil ct, Option.bind_eq_bind, Option.bind_some]
theorem subst_rectype_nil : (x : RecType) → Spec.subst_rectype x [] [] = some x
  | .REC sts => by simp only [Spec.subst_rectype, Spec.minus_recs, subst_subtype_each_nil sts, Option.bind_eq_bind, Option.bind_some]
theorem subst_fieldtype_each_nil : (xs : List FieldType) → Spec.subst_fieldtype_each xs [] [] = some xs
  | [] => rfl
  | x :: xs => by simp only [Spec.subst_fieldtype_each, subst_fieldtype_nil x, subst_fieldtype_each_nil xs, Option.bind_some]
theorem subst_subtype_each_nil : (xs : List SubType) → Spec.subst_subtype_each xs [] [] = some xs
  | [] => rfl
  | x :: xs => by simp only [Spec.subst_subtype_each, subst_subtype_nil x, subst_subtype_each_nil xs, Option.bind_some]
theorem subst_typeuse_each_nil : (xs : List TypeUse) → Spec.subst_typeuse_each xs [] [] = some xs
  | [] => rfl
  | x :: xs => by simp only [Spec.subst_typeuse_each, subst_typeuse_nil x, subst_typeuse_each_nil xs, Option.bind_some]
theorem subst_valtype_each_nil : (xs : List ValType) → Spec.subst_valtype_each xs [] [] = some xs
  | [] => rfl
  | x :: xs => by simp only [Spec.subst_valtype_each, subst_valtype_nil x, subst_valtype_each_nil xs, Option.bind_some]
end

/-! ## Unrolling -/

/-- What `Spec.unrollrt` puts in the place of recursive indices, for `n` of them. -/
abbrev recs (n : Nat) : List TypeVar := (List.range n).map TypeVar.REC
abbrev defs (rt : RecType) (n : Nat) : List TypeUse := (List.range n).map fun i => TypeUse.DEF rt i

theorem recs_length (rt : RecType) (n : Nat) : (recs n).length = (defs rt n).length := by simp

/-- A recursive type inside has recursive indices of its own, so they stay. -/
theorem minus_recs_recs : (is : List Nat) → (f : Nat → TypeUse) → Spec.minus_recs (is.map TypeVar.REC) (is.map f) = some ([], [])
  | [], _ => rfl
  | _ :: is, f => by simpa only [List.map_cons, Spec.minus_recs] using minus_recs_recs is f

theorem subst_rectype_recs (x rt : RecType) (n : Nat) : Spec.subst_rectype x (recs n) (defs rt n) = some x := by
  obtain ⟨sts⟩ := x
  simp only [Spec.subst_rectype, recs, defs, minus_recs_recs, subst_subtype_each_nil, Option.bind_eq_bind, Option.bind_some]

theorem subst_typevar_recs (j : Nat) (f : Nat → TypeUse) : (is : List Nat) →
    Spec.subst_typevar (.REC j) (is.map TypeVar.REC) (is.map f) = some (if j ∈ is then f j else .REC j)
  | [] => rfl
  | i :: is => by
    simp only [List.map_cons, Spec.subst_typevar, TypeVar.REC.injEq, subst_typevar_recs j f is, List.mem_cons]
    by_cases h : j = i <;> simp [h]

/-- A type use in an unrolled type. -/
def unrolledUse (rt : RecType) (n : Nat) : TypeUse → TypeUse
  | .REC j => if j < n then .DEF rt j else .REC j
  | .DEF rt' i => .DEF rt' i
  | .IDX x => .IDX x

theorem subst_typevar_idx (x : TypeIdx) (f : Nat → TypeUse) : (is : List Nat) → Spec.subst_typevar (.IDX x) (is.map TypeVar.REC) (is.map f) = some (.IDX x)
  | [] => rfl
  | i :: is => by simp only [List.map_cons, Spec.subst_typevar, reduceCtorEq, ite_false, subst_typevar_idx x f is]

theorem subst_typeuse_recs (rt : RecType) (n : Nat) (tu : TypeUse) : Spec.subst_typeuse tu (recs n) (defs rt n) = some (unrolledUse rt n tu) := by
  cases tu with
  | IDX x => simp only [Spec.subst_typeuse, recs, defs, subst_typevar_idx, unrolledUse]
  | DEF rt' i => simp only [Spec.subst_typeuse, subst_rectype_recs, Option.bind_eq_bind, Option.bind_some, DefType.toTypeUse, unrolledUse]
  | REC j => simp only [Spec.subst_typeuse, recs, defs, subst_typevar_recs, List.mem_range, unrolledUse]

theorem subst_typeuse_each_recs (rt : RecType) (n : Nat) : (tus : List TypeUse) → Spec.subst_typeuse_each tus (recs n) (defs rt n) = some (tus.map (unrolledUse rt n))
  | [] => rfl
  | tu :: tus => by simp only [Spec.subst_typeuse_each, subst_typeuse_recs, subst_typeuse_each_recs rt n tus, Option.bind_some, List.map_cons]

theorem mapM_get? {α β : Type} (f : α → Option β) : (xs : List α) → (∀ x ∈ xs, ∃ y, f x = some y) → ∃ ys, xs.mapM f = some ys ∧ ∀ i : Nat, ys[i]? = xs[i]?.bind f
  | [], _ => ⟨[], rfl, by simp⟩
  | x :: xs, h => by
    obtain ⟨y, e⟩ := h x (by simp)
    obtain ⟨ys, es, all⟩ := mapM_get? f xs fun x m => h x (by simp [m])
    refine ⟨y :: ys, by simp [List.mapM_cons, e, es], fun i => ?_⟩
    cases i <;> simp [e, all]

/-- spec 016 FR9: a definition of a recursive type, unrolled: its supertypes with the definitions in the place of the indices, and its content substituted. -/
theorem unrolldt_eq (sts : List SubType) (i : Nat) : Spec.unrolldt ⟨.REC sts, i⟩ = sts[i]?.bind fun st => Spec.subst_subtype st (recs sts.length) (defs (.REC sts) sts.length) := by
  obtain ⟨ys, e, all⟩ := mapM_get? (fun st => Spec.subst_subtype st (recs sts.length) (defs (.REC sts) sts.length)) sts
    fun st _ => subst_subtype_isSome st _ _ (recs_length _ _)
  simp only [Spec.unrolldt, Spec.unrollrt, Option.bind_eq_bind, e, Option.bind_some, all]

/-- spec 016 FR9: every definition that is there can be unrolled. -/
theorem unrolldt_of_get {sts : List SubType} {i : Nat} {final? : Option Final} {tus : List TypeUse} {ct : CompType} (h : sts[i]? = some (.SUB final? tus ct)) :
    ∃ ct', Spec.subst_comptype ct (recs sts.length) (defs (.REC sts) sts.length) = some ct' ∧
      Spec.unrolldt ⟨.REC sts, i⟩ = some (.SUB final? (tus.map (unrolledUse (.REC sts) sts.length)) ct') := by
  obtain ⟨ct', e⟩ := subst_comptype_isSome ct (recs sts.length) (defs (.REC sts) sts.length) (recs_length _ _)
  exact ⟨ct', e, by simp only [unrolldt_eq, h, Option.bind_some, Spec.subst_subtype, subst_typeuse_each_recs, e, Option.bind_eq_bind]⟩

end Wasm.Types
