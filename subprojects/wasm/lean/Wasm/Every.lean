import Wasm.Substitution

/-!
# What holds of every heap type in a type

Value types, field types and composite types are made of heap types, and nothing else in them can name a definition. So what is to be shown of one is mostly to be shown of each heap type in it: `CompType.Every P`
says that `P` holds of all (spec 016 FR9).
-/

namespace Wasm

def ValType.Every (P : HeapType → Prop) : ValType → Prop
  | .REF _ ht => P ht
  | _ => True

def StorageType.Every (P : HeapType → Prop) : StorageType → Prop
  | .REF _ ht => P ht
  | _ => True

def FieldType.Every (P : HeapType → Prop) : FieldType → Prop
  | .mk _ zt => zt.Every P

def CompType.Every (P : HeapType → Prop) : CompType → Prop
  | .STRUCT fts => ∀ ft ∈ fts, ft.Every P
  | .ARRAY ft => ft.Every P
  | .FUNC ts us => (∀ t ∈ ts, t.Every P) ∧ ∀ t ∈ us, t.Every P

variable {P Q : HeapType → Prop}

theorem ValType.Every.imp (h : ∀ ht, P ht → Q ht) {t : ValType} (e : t.Every P) : t.Every Q := by cases t <;> first | exact h _ e | trivial

theorem StorageType.Every.imp (h : ∀ ht, P ht → Q ht) {t : StorageType} (e : t.Every P) : t.Every Q := by cases t <;> first | exact h _ e | trivial

theorem FieldType.Every.imp (h : ∀ ht, P ht → Q ht) {t : FieldType} (e : t.Every P) : t.Every Q := by obtain ⟨_, zt⟩ := t; exact StorageType.Every.imp (t := zt) h e

theorem CompType.Every.imp (h : ∀ ht, P ht → Q ht) {t : CompType} (e : t.Every P) : t.Every Q := by
  cases t with
  | STRUCT _ => exact fun ft m => (e ft m).imp h
  | ARRAY _ => exact FieldType.Every.imp h e
  | FUNC _ _ => exact ⟨fun t m => (e.1 t m).imp h, fun t m => (e.2 t m).imp h⟩

theorem ValType.Every.and {t : ValType} (e : t.Every P) (f : t.Every Q) : t.Every fun ht => P ht ∧ Q ht := by cases t <;> first | exact ⟨e, f⟩ | trivial

theorem StorageType.Every.and {t : StorageType} (e : t.Every P) (f : t.Every Q) : t.Every fun ht => P ht ∧ Q ht := by cases t <;> first | exact ⟨e, f⟩ | trivial

theorem FieldType.Every.and {t : FieldType} (e : t.Every P) (f : t.Every Q) : t.Every fun ht => P ht ∧ Q ht := by obtain ⟨_, zt⟩ := t; exact StorageType.Every.and (t := zt) e f

theorem CompType.Every.and {t : CompType} (e : t.Every P) (f : t.Every Q) : t.Every fun ht => P ht ∧ Q ht := by
  cases t with
  | STRUCT _ => exact fun ft m => (e ft m).and (f ft m)
  | ARRAY _ => exact FieldType.Every.and e f
  | FUNC _ _ => exact ⟨fun t m => (e.1 t m).and (f.1 t m), fun t m => (e.2 t m).and (f.2 t m)⟩

/-! ## Valid types -/

theorem valtype_every {C : Context} {t : ValType} (h : Spec.Valtype_ok C t) : t.Every (Spec.Heaptype_ok C) := by
  cases h with
  | num => rename_i n _; cases n <;> trivial
  | vec => rename_i n _; cases n; trivial
  | bot => trivial
  | ref h => cases h; assumption

theorem fieldtype_every {C : Context} {t : FieldType} (h : Spec.Fieldtype_ok C t) : t.Every (Spec.Heaptype_ok C) := by
  cases h with
  | mk h => cases h with
    | pack => rename_i p _; cases p <;> trivial
    | val h => rename_i t; have := valtype_every h; cases t <;> first | exact this | trivial

/-- A composite type is valid if every heap type in it is, and only then. -/
theorem comptype_every {C : Context} {t : CompType} (h : Spec.Comptype_ok C t) : t.Every (Spec.Heaptype_ok C) := by
  cases h with
  | struct all => exact fun ft m => fieldtype_every (all ft m)
  | array h => exact fieldtype_every h
  | func h h' => cases h with | mk h => cases h' with | mk h' => exact ⟨fun t m => valtype_every (h t m), fun t m => valtype_every (h' t m)⟩

/-! ## Substitution -/

section
variable {σ τ ρ : Subst}

theorem ValType.Every.subst_congr {t : ValType} (h : t.Every fun ht => ht.subst σ = ht.subst τ) : t.subst σ = t.subst τ := by
  cases t <;> first | (simp only [ValType.subst, show HeapType.subst _ σ = HeapType.subst _ τ from h]; done) | rfl

theorem FieldType.Every.subst_congr {t : FieldType} (h : t.Every fun ht => ht.subst σ = ht.subst τ) : t.subst σ = t.subst τ := by
  obtain ⟨_, zt⟩ := t
  cases zt <;> first | (simp only [FieldType.subst, StorageType.subst, show HeapType.subst _ σ = HeapType.subst _ τ from h]; done) | rfl

theorem valuesSubst_each (f : ValType → ValType) : (ts : List ValType) → (∀ t ∈ ts, t.subst σ = f t) → valuesSubst ts σ = ts.map f
  | [], _ => rfl
  | t :: ts, h => by simp only [valuesSubst, h t (by simp), valuesSubst_each f ts fun u m => h u (by simp [m]), List.map_cons]

theorem fieldsSubst_each (f : FieldType → FieldType) : (ts : List FieldType) → (∀ t ∈ ts, t.subst σ = f t) → fieldsSubst ts σ = ts.map f
  | [], _ => rfl
  | t :: ts, h => by simp only [fieldsSubst, h t (by simp), fieldsSubst_each f ts fun u m => h u (by simp [m]), List.map_cons]

theorem CompType.Every.subst_congr {t : CompType} (h : t.Every fun ht => ht.subst σ = ht.subst τ) : t.subst σ = t.subst τ := by
  cases t with
  | STRUCT fts => simp only [CompType.subst, fieldsSubst_each (σ := σ) (·.subst τ) fts fun ft m => (h ft m).subst_congr, fieldsSubst_each (σ := τ) (·.subst τ) fts fun _ _ => rfl]
  | ARRAY ft => simp only [CompType.subst, FieldType.Every.subst_congr (t := ft) h]
  | FUNC ts us => simp only [CompType.subst, valuesSubst_each (σ := σ) (·.subst τ) ts fun t m => (h.1 t m).subst_congr, valuesSubst_each (σ := σ) (·.subst τ) us fun t m => (h.2 t m).subst_congr,
      valuesSubst_each (σ := τ) (·.subst τ) ts fun _ _ => rfl, valuesSubst_each (σ := τ) (·.subst τ) us fun _ _ => rfl]

theorem ValType.Every.subst_subst {t : ValType} (h : t.Every fun ht => (ht.subst σ).subst τ = ht.subst ρ) : (t.subst σ).subst τ = t.subst ρ := by
  cases t <;> first | (simp only [ValType.subst, show (HeapType.subst _ σ).subst τ = HeapType.subst _ ρ from h]; done) | rfl

theorem FieldType.Every.subst_subst {t : FieldType} (h : t.Every fun ht => (ht.subst σ).subst τ = ht.subst ρ) : (t.subst σ).subst τ = t.subst ρ := by
  obtain ⟨_, zt⟩ := t
  cases zt <;> first | (simp only [FieldType.subst, StorageType.subst, show (HeapType.subst _ σ).subst τ = HeapType.subst _ ρ from h]; done) | rfl

theorem values_subst_subst : (ts : List ValType) → (∀ t ∈ ts, (t.subst σ).subst τ = t.subst ρ) → valuesSubst (valuesSubst ts σ) τ = valuesSubst ts ρ
  | [], _ => rfl
  | t :: ts, h => by simp only [valuesSubst, h t (by simp), values_subst_subst ts fun u m => h u (by simp [m])]

theorem fields_subst_subst : (ts : List FieldType) → (∀ t ∈ ts, (t.subst σ).subst τ = t.subst ρ) → fieldsSubst (fieldsSubst ts σ) τ = fieldsSubst ts ρ
  | [], _ => rfl
  | t :: ts, h => by simp only [fieldsSubst, h t (by simp), fields_subst_subst ts fun u m => h u (by simp [m])]

/-- Two substitutions one after the other are a third one, where they are that for every heap type. -/
theorem CompType.Every.subst_subst {t : CompType} (h : t.Every fun ht => (ht.subst σ).subst τ = ht.subst ρ) : (t.subst σ).subst τ = t.subst ρ := by
  cases t with
  | STRUCT fts => simp only [CompType.subst, fields_subst_subst fts fun ft m => (h ft m).subst_subst]
  | ARRAY ft => simp only [CompType.subst, FieldType.Every.subst_subst (t := ft) h]
  | FUNC ts us => simp only [CompType.subst, values_subst_subst ts fun t m => (h.1 t m).subst_subst, values_subst_subst us fun t m => (h.2 t m).subst_subst]

end

/-! ## The other way round, and sizes -/

theorem valtype_of_every {C : Context} {t : ValType} (h : t.Every (Spec.Heaptype_ok C)) : Spec.Valtype_ok C t := by
  cases t with
  | I32 => exact .num (numtype := .I32) .mk
  | I64 => exact .num (numtype := .I64) .mk
  | F32 => exact .num (numtype := .F32) .mk
  | F64 => exact .num (numtype := .F64) .mk
  | V128 => exact .vec (vectype := .V128) .mk
  | BOT => exact .bot
  | REF n ht => exact .ref (reftype := .REF n ht) (.mk h)

theorem fieldtype_of_every {C : Context} {t : FieldType} (h : t.Every (Spec.Heaptype_ok C)) : Spec.Fieldtype_ok C t := by
  obtain ⟨m, zt⟩ := t
  refine .mk ?_
  cases zt with
  | I8 => exact .pack (packtype := .I8) .mk
  | I16 => exact .pack (packtype := .I16) .mk
  | I32 => exact .val (valtype := .I32) (valtype_of_every trivial)
  | I64 => exact .val (valtype := .I64) (valtype_of_every trivial)
  | F32 => exact .val (valtype := .F32) (valtype_of_every trivial)
  | F64 => exact .val (valtype := .F64) (valtype_of_every trivial)
  | V128 => exact .val (valtype := .V128) (valtype_of_every trivial)
  | BOT => exact .val (valtype := .BOT) (valtype_of_every trivial)
  | REF n ht => exact .val (valtype := .REF n ht) (valtype_of_every h)

/-- A composite type is valid if every heap type in it is. -/
theorem comptype_of_every {C : Context} {t : CompType} (h : t.Every (Spec.Heaptype_ok C)) : Spec.Comptype_ok C t := by
  cases t with
  | STRUCT _ => exact .struct fun ft m => fieldtype_of_every (h ft m)
  | ARRAY _ => exact .array (fieldtype_of_every h)
  | FUNC _ _ => exact .func (.mk fun t m => valtype_of_every (h.1 t m)) (.mk fun t m => valtype_of_every (h.2 t m))

theorem ValType.Every.of_subst {σ : Subst} {t : ValType} (h : t.Every fun ht => P (ht.subst σ)) : (t.subst σ).Every P := by cases t <;> first | exact h | trivial

theorem FieldType.Every.of_subst {σ : Subst} {t : FieldType} (h : t.Every fun ht => P (ht.subst σ)) : (t.subst σ).Every P := by obtain ⟨_, zt⟩ := t; cases zt <;> first | exact h | trivial

theorem CompType.Every.of_subst {σ : Subst} {t : CompType} (h : t.Every fun ht => P (ht.subst σ)) : (t.subst σ).Every P := by
  cases t with
  | STRUCT fts =>
    simp only [CompType.subst, fieldsSubst_each (·.subst σ) fts fun _ _ => rfl]
    intro ft m
    obtain ⟨ft', m', rfl⟩ := List.mem_map.mp m
    exact (h ft' m').of_subst
  | ARRAY ft => exact FieldType.Every.of_subst (t := ft) h
  | FUNC ts us =>
    simp only [CompType.subst, valuesSubst_each (·.subst σ) ts fun _ _ => rfl, valuesSubst_each (·.subst σ) us fun _ _ => rfl]
    constructor <;> intro t m <;> obtain ⟨t', m', rfl⟩ := List.mem_map.mp m
    · exact (h.1 t' m').of_subst
    · exact (h.2 t' m').of_subst

theorem ValType.every_size (σ : Subst) (t : ValType) : t.Every fun ht => sizeOf (ht.subst σ) < sizeOf (t.subst σ) := by
  cases t <;> first | trivial | (simp only [ValType.Every, ValType.subst, ValType.REF.sizeOf_spec]; omega)

theorem FieldType.every_size (σ : Subst) (t : FieldType) : t.Every fun ht => sizeOf (ht.subst σ) < sizeOf (t.subst σ) := by
  obtain ⟨_, zt⟩ := t
  cases zt <;> first | trivial | (simp only [FieldType.Every, StorageType.Every, FieldType.subst, StorageType.subst, FieldType.mk.sizeOf_spec, StorageType.REF.sizeOf_spec]; omega)

/-- What a heap type in a composite type becomes by a substitution is smaller than what the composite type becomes. -/
theorem CompType.every_size (σ : Subst) (t : CompType) : t.Every fun ht => sizeOf (ht.subst σ) < sizeOf (t.subst σ) := by
  cases t with
  | STRUCT fts =>
    intro ft m
    refine (FieldType.every_size σ ft).imp fun ht l => ?_
    have := List.sizeOf_lt_of_mem (List.mem_map_of_mem (f := (·.subst σ)) m)
    simp only [CompType.subst, fieldsSubst_each (·.subst σ) fts fun _ _ => rfl, CompType.STRUCT.sizeOf_spec]
    omega
  | ARRAY ft => exact (FieldType.every_size σ ft).imp fun ht l => by simp only [CompType.subst, CompType.ARRAY.sizeOf_spec]; omega
  | FUNC ts us =>
    simp only [CompType.subst, valuesSubst_each (·.subst σ) ts fun _ _ => rfl, valuesSubst_each (·.subst σ) us fun _ _ => rfl, CompType.FUNC.sizeOf_spec]
    constructor <;> intro t m <;> refine (ValType.every_size σ t).imp fun ht l => ?_ <;> have := List.sizeOf_lt_of_mem (List.mem_map_of_mem (f := (·.subst σ)) m) <;> omega

/-! ## From a type that was substituted in to its parts -/

theorem ValType.Every.to_subst {σ : Subst} {t : ValType} (h : (t.subst σ).Every P) : t.Every fun ht => P (ht.subst σ) := by cases t <;> first | exact h | trivial

theorem FieldType.Every.to_subst {σ : Subst} {t : FieldType} (h : (t.subst σ).Every P) : t.Every fun ht => P (ht.subst σ) := by obtain ⟨_, zt⟩ := t; cases zt <;> first | exact h | trivial

theorem CompType.Every.to_subst {σ : Subst} {t : CompType} (h : (t.subst σ).Every P) : t.Every fun ht => P (ht.subst σ) := by
  cases t with
  | STRUCT fts =>
    simp only [CompType.subst, fieldsSubst_each (·.subst σ) fts fun _ _ => rfl] at h
    exact fun ft m => (h _ (List.mem_map_of_mem (f := (·.subst σ)) m)).to_subst
  | ARRAY ft => exact FieldType.Every.to_subst (t := ft) h
  | FUNC ts us =>
    simp only [CompType.subst, valuesSubst_each (·.subst σ) ts fun _ _ => rfl, valuesSubst_each (·.subst σ) us fun _ _ => rfl] at h
    exact ⟨fun t m => (h.1 _ (List.mem_map_of_mem (f := (·.subst σ)) m)).to_subst, fun t m => (h.2 _ (List.mem_map_of_mem (f := (·.subst σ)) m)).to_subst⟩

theorem ValType.every_of_eq {σ τ : Subst} {t : ValType} (h : t.subst σ = t.subst τ) : t.Every fun ht => ht.subst σ = ht.subst τ := by
  cases t <;> first | trivial | exact (ValType.REF.inj h).2

theorem FieldType.every_of_eq {σ τ : Subst} {t : FieldType} (h : t.subst σ = t.subst τ) : t.Every fun ht => ht.subst σ = ht.subst τ := by
  obtain ⟨_, zt⟩ := t
  cases zt <;> first | trivial | exact (StorageType.REF.inj (FieldType.mk.inj h).2).2

theorem map_eq_each {α β : Type} {f g : α → β} : {xs : List α} → xs.map f = xs.map g → ∀ x ∈ xs, f x = g x
  | [], _, _, m => by cases m
  | y :: ys, h, x, m => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp m with rfl | m
    · exact h.1
    · exact map_eq_each h.2 x m

/-- Two substitutions that make the same of a composite type make the same of each heap type in it. -/
theorem CompType.every_of_eq {σ τ : Subst} {t : CompType} (h : t.subst σ = t.subst τ) : t.Every fun ht => ht.subst σ = ht.subst τ := by
  cases t with
  | STRUCT fts =>
    simp only [CompType.subst, fieldsSubst_each (σ := σ) (·.subst σ) fts fun _ _ => rfl, fieldsSubst_each (σ := τ) (·.subst τ) fts fun _ _ => rfl, CompType.STRUCT.injEq] at h
    exact fun ft m => FieldType.every_of_eq (map_eq_each h ft m)
  | ARRAY ft => exact FieldType.every_of_eq (t := ft) (CompType.ARRAY.inj h)
  | FUNC ts us =>
    simp only [CompType.subst, valuesSubst_each (σ := σ) (·.subst σ) ts fun _ _ => rfl, valuesSubst_each (σ := τ) (·.subst τ) ts fun _ _ => rfl,
      valuesSubst_each (σ := σ) (·.subst σ) us fun _ _ => rfl, valuesSubst_each (σ := τ) (·.subst τ) us fun _ _ => rfl, CompType.FUNC.injEq] at h
    exact ⟨fun t m => ValType.every_of_eq (map_eq_each h.1 t m), fun t m => ValType.every_of_eq (map_eq_each h.2 t m)⟩

end Wasm
