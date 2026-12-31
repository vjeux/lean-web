import Wasm.Gen.ValidationSubtyping

/-!
# Substitution as a total function

`Spec.subst_typeuse` and the eleven functions beside it take two lists of one length, variables and what they stand for, and give a type or nothing. For lists of one length they always give a type, the one in
which a function from variables to type uses was applied everywhere (`subst_heaptype_eq` and the others). So the laws of substitution can be said without lists: nothing changes where every variable stands
for itself (`HeapType.subst_id`), and two substitutions are one (`HeapType.subst_subst`; spec 016 FR9).
-/

namespace Wasm

/-- What each type variable stands for. -/
abbrev Subst := TypeVar → TypeUse

/-- Inside of a recursive type its own indices stay, and only the indices of types are replaced. -/
def Subst.inner (σ : Subst) : Subst
  | .IDX x => σ (.IDX x)
  | .REC j => .REC j

mutual
def TypeUse.subst : TypeUse → Subst → TypeUse
  | .IDX x, σ => σ (.IDX x)
  | .REC j, σ => σ (.REC j)
  | .DEF rt i, σ => .DEF (rt.subst σ) i
termination_by structural x => x
def HeapType.subst : HeapType → Subst → HeapType
  | .IDX x, σ => (σ (.IDX x)).toHeapType
  | .REC j, σ => (σ (.REC j)).toHeapType
  | .DEF rt i, σ => .DEF (rt.subst σ) i
  | .ANY, _ => .ANY | .EQ, _ => .EQ | .I31, _ => .I31 | .STRUCT, _ => .STRUCT | .ARRAY, _ => .ARRAY | .NONE, _ => .NONE | .FUNC, _ => .FUNC | .NOFUNC, _ => .NOFUNC
  | .EXN, _ => .EXN | .NOEXN, _ => .NOEXN | .EXTERN, _ => .EXTERN | .NOEXTERN, _ => .NOEXTERN | .BOT, _ => .BOT
termination_by structural x => x
def ValType.subst : ValType → Subst → ValType
  | .REF null? ht, σ => .REF null? (ht.subst σ)
  | .I32, _ => .I32 | .I64, _ => .I64 | .F32, _ => .F32 | .F64, _ => .F64 | .V128, _ => .V128 | .BOT, _ => .BOT
termination_by structural x => x
def StorageType.subst : StorageType → Subst → StorageType
  | .REF null? ht, σ => .REF null? (ht.subst σ)
  | .I32, _ => .I32 | .I64, _ => .I64 | .F32, _ => .F32 | .F64, _ => .F64 | .V128, _ => .V128 | .BOT, _ => .BOT | .I8, _ => .I8 | .I16, _ => .I16
termination_by structural x => x
def FieldType.subst : FieldType → Subst → FieldType
  | .mk mut? zt, σ => .mk mut? (zt.subst σ)
termination_by structural x => x
def CompType.subst : CompType → Subst → CompType
  | .STRUCT fts, σ => .STRUCT (fieldsSubst fts σ)
  | .ARRAY ft, σ => .ARRAY (ft.subst σ)
  | .FUNC ts us, σ => .FUNC (valuesSubst ts σ) (valuesSubst us σ)
termination_by structural x => x
def SubType.subst : SubType → Subst → SubType
  | .SUB final? tus ct, σ => .SUB final? (usesSubst tus σ) (ct.subst σ)
termination_by structural x => x
def RecType.subst : RecType → Subst → RecType
  | .REC sts, σ => .REC (subtypesSubst sts σ.inner)
termination_by structural x => x
def fieldsSubst : List FieldType → Subst → List FieldType
  | [], _ => []
  | x :: xs, σ => x.subst σ :: fieldsSubst xs σ
termination_by structural x => x
def subtypesSubst : List SubType → Subst → List SubType
  | [], _ => []
  | x :: xs, σ => x.subst σ :: subtypesSubst xs σ
termination_by structural x => x
def usesSubst : List TypeUse → Subst → List TypeUse
  | [], _ => []
  | x :: xs, σ => x.subst σ :: usesSubst xs σ
termination_by structural x => x
def valuesSubst : List ValType → Subst → List ValType
  | [], _ => []
  | x :: xs, σ => x.subst σ :: valuesSubst xs σ
termination_by structural x => x
end

def DefType.subst (d : DefType) (σ : Subst) : DefType := ⟨d.rectype.subst σ, d.n⟩

def ExternType.subst : ExternType → Subst → ExternType
  | .TAG tu, σ => .TAG (tu.subst σ)
  | .GLOBAL gt, σ => .GLOBAL ⟨gt.mut?, gt.valtype.subst σ⟩
  | .MEM mt, _ => .MEM mt
  | .TABLE tt, σ => .TABLE ⟨tt.addrtype, tt.limits, ⟨tt.reftype.null?, tt.reftype.heaptype.subst σ⟩⟩
  | .FUNC tu, σ => .FUNC (tu.subst σ)

theorem usesSubst_eq (σ : Subst) : (tus : List TypeUse) → usesSubst tus σ = tus.map (·.subst σ)
  | [] => rfl
  | tu :: tus => by simp only [usesSubst, usesSubst_eq σ tus, List.map_cons]

theorem subtypesSubst_eq (σ : Subst) : (sts : List SubType) → subtypesSubst sts σ = sts.map (·.subst σ)
  | [] => rfl
  | st :: sts => by simp only [subtypesSubst, subtypesSubst_eq σ sts, List.map_cons]

/-! ## The functions of the specification -/

/-- What a variable stands for by two lists. -/
def look (tvs : List TypeVar) (tus : List TypeUse) : Subst := fun tv => (Spec.subst_typevar tv tvs tus).getD tv.toTypeUse

theorem subst_typevar_eq (tv : TypeVar) : {tvs : List TypeVar} → {tus : List TypeUse} → tvs.length = tus.length → Spec.subst_typevar tv tvs tus = some (look tvs tus tv)
  | [], [], _ => rfl
  | v :: tvs, u :: tus, h => by
    have := subst_typevar_eq tv (tvs := tvs) (tus := tus) (by simpa using h)
    simp only [look, Spec.subst_typevar] at this ⊢
    split
    · rfl
    · exact this
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem look_cons (v tv : TypeVar) (u : TypeUse) (tvs : List TypeVar) (tus : List TypeUse) : look (v :: tvs) (u :: tus) tv = if tv = v then u else look tvs tus tv := by
  simp only [look, Spec.subst_typevar]; split <;> rfl

theorem minus_recs_eq : {tvs : List TypeVar} → {tus : List TypeUse} → tvs.length = tus.length →
    ∃ v, Spec.minus_recs tvs tus = some v ∧ v.1.length = v.2.length ∧ look v.1 v.2 = (look tvs tus).inner
  | [], [], _ => ⟨_, rfl, rfl, by funext tv; cases tv <;> rfl⟩
  | .REC j :: tvs, u :: tus, h => by
    obtain ⟨v, e, l, s⟩ := minus_recs_eq (tvs := tvs) (tus := tus) (by simpa using h)
    refine ⟨v, by simpa [Spec.minus_recs] using e, l, ?_⟩
    rw [s]; funext tv
    cases tv <;> simp [Subst.inner, look_cons]
  | .IDX x :: tvs, u :: tus, h => by
    obtain ⟨v, e, l, s⟩ := minus_recs_eq (tvs := tvs) (tus := tus) (by simpa using h)
    refine ⟨(.IDX x :: v.1, u :: v.2), by simp [Spec.minus_recs, e], by simp [l], ?_⟩
    funext tv
    cases tv <;> simp [Subst.inner, look_cons, s]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

mutual
theorem subst_typeuse_eq : (x : TypeUse) → {tvs : List TypeVar} → {tus : List TypeUse} → tvs.length = tus.length → Spec.subst_typeuse x tvs tus = some (x.subst (look tvs tus))
  | .IDX _, _, _, h | .REC _, _, _, h => by simp only [Spec.subst_typeuse, TypeUse.subst, subst_typevar_eq _ h]
  | .DEF rt _, _, _, h => by simp [Spec.subst_typeuse, TypeUse.subst, subst_rectype_eq rt h, DefType.toTypeUse]
theorem subst_heaptype_eq : (x : HeapType) → {tvs : List TypeVar} → {tus : List TypeUse} → tvs.length = tus.length → Spec.subst_heaptype x tvs tus = some (x.subst (look tvs tus))
  | .IDX _, _, _, h | .REC _, _, _, h => by simp [Spec.subst_heaptype, HeapType.subst, subst_typevar_eq _ h]
  | .DEF rt _, _, _, h => by simp [Spec.subst_heaptype, HeapType.subst, subst_rectype_eq rt h, DefType.toHeapType]
  | .ANY, _, _, _ | .EQ, _, _, _ | .I31, _, _, _ | .STRUCT, _, _, _ | .ARRAY, _, _, _ | .NONE, _, _, _ | .FUNC, _, _, _ | .NOFUNC, _, _, _ | .EXN, _, _, _ | .NOEXN, _, _, _
  | .EXTERN, _, _, _ | .NOEXTERN, _, _, _ | .BOT, _, _, _ => rfl
theorem subst_valtype_eq : (x : ValType) → {tvs : List TypeVar} → {tus : List TypeUse} → tvs.length = tus.length → Spec.subst_valtype x tvs tus = some (x.subst (look tvs tus))
  | .REF _ ht, _, _, h => by simp [Spec.subst_valtype, ValType.subst, subst_heaptype_eq ht h, RefType.toValType]
  | .I32, _, _, _ | .I64, _, _, _ | .F32, _, _, _ | .F64, _, _, _ | .V128, _, _, _ | .BOT, _, _, _ => rfl
theorem subst_storagetype_eq : (x : StorageType) → {tvs : List TypeVar} → {tus : List TypeUse} → tvs.length = tus.length →
    Spec.subst_storagetype x tvs tus = some (x.subst (look tvs tus))
  | .REF _ ht, _, _, h => by simp [Spec.subst_storagetype, StorageType.subst, subst_heaptype_eq ht h, RefType.toValType, ValType.toStorageType]
  | .I32, _, _, _ | .I64, _, _, _ | .F32, _, _, _ | .F64, _, _, _ | .V128, _, _, _ | .BOT, _, _, _ | .I8, _, _, _ | .I16, _, _, _ => rfl
theorem subst_fieldtype_eq : (x : FieldType) → {tvs : List TypeVar} → {tus : List TypeUse} → tvs.length = tus.length → Spec.subst_fieldtype x tvs tus = some (x.subst (look tvs tus))
  | .mk _ zt, _, _, h => by simp [Spec.subst_fieldtype, FieldType.subst, subst_storagetype_eq zt h]
theorem subst_comptype_eq : (x : CompType) → {tvs : List TypeVar} → {tus : List TypeUse} → tvs.length = tus.length → Spec.subst_comptype x tvs tus = some (x.subst (look tvs tus))
  | .STRUCT fts, _, _, h => by simp [Spec.subst_comptype, CompType.subst, subst_fieldtype_each_eq fts h]
  | .ARRAY ft, _, _, h => by simp [Spec.subst_comptype, CompType.subst, subst_fieldtype_eq ft h]
  | .FUNC ts us, _, _, h => by simp [Spec.subst_comptype, CompType.subst, subst_valtype_each_eq ts h, subst_valtype_each_eq us h]
theorem subst_subtype_eq : (x : SubType) → {tvs : List TypeVar} → {tus : List TypeUse} → tvs.length = tus.length → Spec.subst_subtype x tvs tus = some (x.subst (look tvs tus))
  | .SUB _ us ct, _, _, h => by simp [Spec.subst_subtype, SubType.subst, subst_typeuse_each_eq us h, subst_comptype_eq ct h]
theorem subst_rectype_eq : (x : RecType) → {tvs : List TypeVar} → {tus : List TypeUse} → tvs.length = tus.length → Spec.subst_rectype x tvs tus = some (x.subst (look tvs tus))
  | .REC sts, _, _, h => by
    obtain ⟨v, e, l, s⟩ := minus_recs_eq h
    simp [Spec.subst_rectype, RecType.subst, e, subst_subtype_each_eq sts l, s]
theorem subst_fieldtype_each_eq : (xs : List FieldType) → {tvs : List TypeVar} → {tus : List TypeUse} → tvs.length = tus.length →
    Spec.subst_fieldtype_each xs tvs tus = some (fieldsSubst xs (look tvs tus))
  | [], _, _, _ => rfl
  | x :: xs, _, _, h => by simp [Spec.subst_fieldtype_each, fieldsSubst, subst_fieldtype_eq x h, subst_fieldtype_each_eq xs h]
theorem subst_subtype_each_eq : (xs : List SubType) → {tvs : List TypeVar} → {tus : List TypeUse} → tvs.length = tus.length →
    Spec.subst_subtype_each xs tvs tus = some (subtypesSubst xs (look tvs tus))
  | [], _, _, _ => rfl
  | x :: xs, _, _, h => by simp [Spec.subst_subtype_each, subtypesSubst, subst_subtype_eq x h, subst_subtype_each_eq xs h]
theorem subst_typeuse_each_eq : (xs : List TypeUse) → {tvs : List TypeVar} → {tus : List TypeUse} → tvs.length = tus.length →
    Spec.subst_typeuse_each xs tvs tus = some (usesSubst xs (look tvs tus))
  | [], _, _, _ => rfl
  | x :: xs, _, _, h => by simp [Spec.subst_typeuse_each, usesSubst, subst_typeuse_eq x h, subst_typeuse_each_eq xs h]
theorem subst_valtype_each_eq : (xs : List ValType) → {tvs : List TypeVar} → {tus : List TypeUse} → tvs.length = tus.length →
    Spec.subst_valtype_each xs tvs tus = some (valuesSubst xs (look tvs tus))
  | [], _, _, _ => rfl
  | x :: xs, _, _, h => by simp [Spec.subst_valtype_each, valuesSubst, subst_valtype_eq x h, subst_valtype_each_eq xs h]
end

theorem subst_deftype_eq (d : DefType) {tvs : List TypeVar} {tus : List TypeUse} (h : tvs.length = tus.length) : Spec.subst_deftype d tvs tus = some (d.subst (look tvs tus)) := by
  obtain ⟨rt, i⟩ := d
  simp [Spec.subst_deftype, DefType.subst, subst_rectype_eq rt h]

theorem subst_externtype_eq (x : ExternType) {tvs : List TypeVar} {tus : List TypeUse} (h : tvs.length = tus.length) : Spec.subst_externtype x tvs tus = some (x.subst (look tvs tus)) := by
  cases x with
  | TAG tu | FUNC tu => simp [Spec.subst_externtype, Spec.subst_tagtype, ExternType.subst, subst_typeuse_eq tu h]
  | GLOBAL gt => obtain ⟨m, t⟩ := gt; simp [Spec.subst_externtype, Spec.subst_globaltype, ExternType.subst, subst_valtype_eq t h]
  | MEM mt => obtain ⟨t, l, s⟩ := mt; rfl
  | TABLE tt => obtain ⟨t, l, ⟨n, r⟩⟩ := tt; simp [Spec.subst_externtype, Spec.subst_tabletype, Spec.subst_reftype, ExternType.subst, subst_heaptype_eq r h]

/-! ## Two laws -/

theorem Subst.inner_id : Subst.inner TypeVar.toTypeUse = TypeVar.toTypeUse := by funext tv; cases tv <;> rfl

mutual
theorem TypeUse.subst_id : (x : TypeUse) → x.subst TypeVar.toTypeUse = x
  | .IDX _ | .REC _ => rfl
  | .DEF rt _ => by simp only [TypeUse.subst, RecType.subst_id rt]
theorem HeapType.subst_id : (x : HeapType) → x.subst TypeVar.toTypeUse = x
  | .DEF rt _ => by simp only [HeapType.subst, RecType.subst_id rt]
  | .IDX _ | .REC _ | .ANY | .EQ | .I31 | .STRUCT | .ARRAY | .NONE | .FUNC | .NOFUNC | .EXN | .NOEXN | .EXTERN | .NOEXTERN | .BOT => rfl
theorem ValType.subst_id : (x : ValType) → x.subst TypeVar.toTypeUse = x
  | .REF _ ht => by simp only [ValType.subst, HeapType.subst_id ht]
  | .I32 | .I64 | .F32 | .F64 | .V128 | .BOT => rfl
theorem StorageType.subst_id : (x : StorageType) → x.subst TypeVar.toTypeUse = x
  | .REF _ ht => by simp only [StorageType.subst, HeapType.subst_id ht]
  | .I32 | .I64 | .F32 | .F64 | .V128 | .BOT | .I8 | .I16 => rfl
theorem FieldType.subst_id : (x : FieldType) → x.subst TypeVar.toTypeUse = x
  | .mk _ zt => by simp only [FieldType.subst, StorageType.subst_id zt]
theorem CompType.subst_id : (x : CompType) → x.subst TypeVar.toTypeUse = x
  | .STRUCT fts => by simp only [CompType.subst, fieldsSubst_id fts]
  | .ARRAY ft => by simp only [CompType.subst, FieldType.subst_id ft]
  | .FUNC ts us => by simp only [CompType.subst, valuesSubst_id ts, valuesSubst_id us]
theorem SubType.subst_id : (x : SubType) → x.subst TypeVar.toTypeUse = x
  | .SUB _ us ct => by simp only [SubType.subst, usesSubst_id us, CompType.subst_id ct]
theorem RecType.subst_id : (x : RecType) → x.subst TypeVar.toTypeUse = x
  | .REC sts => by simp only [RecType.subst, Subst.inner_id, subtypesSubst_id sts]
theorem fieldsSubst_id : (xs : List FieldType) → fieldsSubst xs TypeVar.toTypeUse = xs
  | [] => rfl
  | x :: xs => by simp only [fieldsSubst, FieldType.subst_id x, fieldsSubst_id xs]
theorem subtypesSubst_id : (xs : List SubType) → subtypesSubst xs TypeVar.toTypeUse = xs
  | [] => rfl
  | x :: xs => by simp only [subtypesSubst, SubType.subst_id x, subtypesSubst_id xs]
theorem usesSubst_id : (xs : List TypeUse) → usesSubst xs TypeVar.toTypeUse = xs
  | [] => rfl
  | x :: xs => by simp only [usesSubst, TypeUse.subst_id x, usesSubst_id xs]
theorem valuesSubst_id : (xs : List ValType) → valuesSubst xs TypeVar.toTypeUse = xs
  | [] => rfl
  | x :: xs => by simp only [valuesSubst, ValType.subst_id x, valuesSubst_id xs]
end

/-- One substitution and then another one. -/
def Subst.andThen (σ τ : Subst) : Subst := fun tv => (σ tv).subst τ

/-- What a substitution puts in the place of an index of a type has no recursive index that is free: under a recursive type it would become one of that type. -/
def Subst.IsApart (σ : Subst) : Prop := ∀ x j, σ (.IDX x) ≠ .REC j

theorem TypeUse.subst_congr_def (tu : TypeUse) (σ τ : Subst) (h : ∀ tv : TypeVar, tu = tv.toTypeUse → σ tv = τ tv) (same : ∀ x, σ (.IDX x) = τ (.IDX x)) : tu.subst σ = tu.subst τ := by
  cases tu with
  | IDX x => exact h (.IDX x) rfl
  | REC j => exact h (.REC j) rfl
  | DEF rt i =>
    have : σ.inner = τ.inner := by funext tv; cases tv <;> simp [Subst.inner, same]
    obtain ⟨sts⟩ := rt
    simp only [TypeUse.subst, RecType.subst, this]

theorem Subst.inner_andThen {σ τ : Subst} (h : σ.IsApart) : (σ.andThen τ).inner = σ.inner.andThen τ.inner := by
  funext tv
  cases tv with
  | REC j => rfl
  | IDX x =>
    refine TypeUse.subst_congr_def _ _ _ (fun tv e => ?_) fun _ => rfl
    cases tv with
    | IDX _ => rfl
    | REC j => exact absurd e (h x j)

theorem Subst.IsApart.inner {σ : Subst} (h : σ.IsApart) : σ.inner.IsApart := h

theorem TypeUse.toHeapType_subst (tu : TypeUse) (σ : Subst) : tu.toHeapType.subst σ = (tu.subst σ).toHeapType := by cases tu <;> rfl

mutual
theorem TypeUse.subst_subst : (x : TypeUse) → {σ τ : Subst} → σ.IsApart → (x.subst σ).subst τ = x.subst (σ.andThen τ)
  | .IDX _, _, _, _ | .REC _, _, _, _ => rfl
  | .DEF rt _, _, _, h => by simp only [TypeUse.subst, RecType.subst_subst rt h]
theorem HeapType.subst_subst : (x : HeapType) → {σ τ : Subst} → σ.IsApart → (x.subst σ).subst τ = x.subst (σ.andThen τ)
  | .IDX _, _, _, _ | .REC _, _, _, _ => TypeUse.toHeapType_subst _ _
  | .DEF rt _, _, _, h => by simp only [HeapType.subst, RecType.subst_subst rt h]
  | .ANY, _, _, _ | .EQ, _, _, _ | .I31, _, _, _ | .STRUCT, _, _, _ | .ARRAY, _, _, _ | .NONE, _, _, _ | .FUNC, _, _, _ | .NOFUNC, _, _, _ | .EXN, _, _, _ | .NOEXN, _, _, _
  | .EXTERN, _, _, _ | .NOEXTERN, _, _, _ | .BOT, _, _, _ => rfl
theorem ValType.subst_subst : (x : ValType) → {σ τ : Subst} → σ.IsApart → (x.subst σ).subst τ = x.subst (σ.andThen τ)
  | .REF _ ht, _, _, h => by simp only [ValType.subst, HeapType.subst_subst ht h]
  | .I32, _, _, _ | .I64, _, _, _ | .F32, _, _, _ | .F64, _, _, _ | .V128, _, _, _ | .BOT, _, _, _ => rfl
theorem StorageType.subst_subst : (x : StorageType) → {σ τ : Subst} → σ.IsApart → (x.subst σ).subst τ = x.subst (σ.andThen τ)
  | .REF _ ht, _, _, h => by simp only [StorageType.subst, HeapType.subst_subst ht h]
  | .I32, _, _, _ | .I64, _, _, _ | .F32, _, _, _ | .F64, _, _, _ | .V128, _, _, _ | .BOT, _, _, _ | .I8, _, _, _ | .I16, _, _, _ => rfl
theorem FieldType.subst_subst : (x : FieldType) → {σ τ : Subst} → σ.IsApart → (x.subst σ).subst τ = x.subst (σ.andThen τ)
  | .mk _ zt, _, _, h => by simp only [FieldType.subst, StorageType.subst_subst zt h]
theorem CompType.subst_subst : (x : CompType) → {σ τ : Subst} → σ.IsApart → (x.subst σ).subst τ = x.subst (σ.andThen τ)
  | .STRUCT fts, _, _, h => by simp only [CompType.subst, fieldsSubst_subst fts h]
  | .ARRAY ft, _, _, h => by simp only [CompType.subst, FieldType.subst_subst ft h]
  | .FUNC ts us, _, _, h => by simp only [CompType.subst, valuesSubst_subst ts h, valuesSubst_subst us h]
theorem SubType.subst_subst : (x : SubType) → {σ τ : Subst} → σ.IsApart → (x.subst σ).subst τ = x.subst (σ.andThen τ)
  | .SUB _ us ct, _, _, h => by simp only [SubType.subst, usesSubst_subst us h, CompType.subst_subst ct h]
theorem RecType.subst_subst : (x : RecType) → {σ τ : Subst} → σ.IsApart → (x.subst σ).subst τ = x.subst (σ.andThen τ)
  | .REC sts, _, _, h => by simp only [RecType.subst, subtypesSubst_subst sts h.inner, Subst.inner_andThen h]
theorem fieldsSubst_subst : (xs : List FieldType) → {σ τ : Subst} → σ.IsApart → fieldsSubst (fieldsSubst xs σ) τ = fieldsSubst xs (σ.andThen τ)
  | [], _, _, _ => rfl
  | x :: xs, _, _, h => by simp only [fieldsSubst, FieldType.subst_subst x h, fieldsSubst_subst xs h]
theorem subtypesSubst_subst : (xs : List SubType) → {σ τ : Subst} → σ.IsApart → subtypesSubst (subtypesSubst xs σ) τ = subtypesSubst xs (σ.andThen τ)
  | [], _, _, _ => rfl
  | x :: xs, _, _, h => by simp only [subtypesSubst, SubType.subst_subst x h, subtypesSubst_subst xs h]
theorem usesSubst_subst : (xs : List TypeUse) → {σ τ : Subst} → σ.IsApart → usesSubst (usesSubst xs σ) τ = usesSubst xs (σ.andThen τ)
  | [], _, _, _ => rfl
  | x :: xs, _, _, h => by simp only [usesSubst, TypeUse.subst_subst x h, usesSubst_subst xs h]
theorem valuesSubst_subst : (xs : List ValType) → {σ τ : Subst} → σ.IsApart → valuesSubst (valuesSubst xs σ) τ = valuesSubst xs (σ.andThen τ)
  | [], _, _, _ => rfl
  | x :: xs, _, _, h => by simp only [valuesSubst, ValType.subst_subst x h, valuesSubst_subst xs h]
end

end Wasm
