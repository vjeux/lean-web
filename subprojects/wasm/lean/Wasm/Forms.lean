import Wasm.Every

/-!
# What the rules for subtypes say of each form of type

The rules of `Valtype_sub`, `Storagetype_sub`, `Fieldtype_sub`, `Resulttype_sub` and `Comptype_sub` go by the form of a type, so of two types of known form they say something that has no rules any more: value types
are the same or two references (`val_cases`), a packed type is below itself alone, and structures and functions are compared part by part (spec 016 FR9).
-/

namespace Wasm.Types

variable {C : Context}

/-! ## Value types -/

/-- What `Valtype_sub` says of each kind of value type. -/
theorem val_cases {a b : ValType} : Spec.Valtype_sub C a b ↔ a = .BOT ∨ (a = b ∧ ∀ n ht, a ≠ .REF n ht) ∨
    ∃ n h n' h', a = .REF n h ∧ b = .REF n' h' ∧ (n = none ∨ n' ≠ none) ∧ Spec.Heaptype_sub C h h' := by
  constructor
  · intro h
    cases h with
    | num h => rename_i x _; cases h; exact .inr (.inl ⟨rfl, by cases x <;> exact fun _ _ h => by cases h⟩)
    | vec h => rename_i x _; cases h; exact .inr (.inl ⟨rfl, by cases x; exact fun _ _ h => by cases h⟩)
    | bot => exact .inl rfl
    | ref h =>
      refine .inr (.inr ?_)
      cases h with
      | nonnull s => exact ⟨_, _, _, _, rfl, rfl, .inl rfl, s⟩
      | null s => exact ⟨_, _, _, _, rfl, rfl, .inr (by simp), s⟩
  · rintro (rfl | ⟨rfl, n⟩ | ⟨n, h, n', h', rfl, rfl, e, s⟩)
    · exact .bot
    · cases a with
      | I32 => exact .num (numtype_1 := .I32) .mk
      | I64 => exact .num (numtype_1 := .I64) .mk
      | F32 => exact .num (numtype_1 := .F32) .mk
      | F64 => exact .num (numtype_1 := .F64) .mk
      | V128 => exact .vec (vectype_1 := .V128) .mk
      | BOT => exact .bot
      | REF m ht => exact absurd rfl (n m ht)
    · cases n' with
      | none => obtain rfl : n = none := e.resolve_right (by simp); exact .ref (reftype_1 := .REF none h) (reftype_2 := .REF none h') (.nonnull s)
      | some u => exact .ref (reftype_1 := .REF n h) (reftype_2 := .REF (some u) h') (.null s)

theorem ref_ok {n : Option Null} {h : HeapType} : Spec.Valtype_ok C (.REF n h) ↔ Spec.Heaptype_ok C h := by
  constructor
  · intro o
    generalize e : ValType.REF n h = t at o
    cases o with
    | num => rename_i x _; cases x <;> cases e
    | vec => rename_i x _; cases x; cases e
    | bot => cases e
    | ref r => cases r; cases e; assumption
  · exact fun o => .ref (reftype := .REF n h) (.mk o)

/-! ## Storage types -/

/-- A storage type is a value type or a packed one. -/
theorem storage_cases (t : StorageType) : (∃ u : ValType, t = u.toStorageType) ∨ ∃ p : PackType, t = p.toStorageType := by
  cases t with
  | I8 => exact .inr ⟨.I8, rfl⟩
  | I16 => exact .inr ⟨.I16, rfl⟩
  | I32 => exact .inl ⟨.I32, rfl⟩
  | I64 => exact .inl ⟨.I64, rfl⟩
  | F32 => exact .inl ⟨.F32, rfl⟩
  | F64 => exact .inl ⟨.F64, rfl⟩
  | V128 => exact .inl ⟨.V128, rfl⟩
  | REF n ht => exact .inl ⟨.REF n ht, rfl⟩
  | BOT => exact .inl ⟨.BOT, rfl⟩

theorem toStorageType_inj {a b : ValType} (h : a.toStorageType = b.toStorageType) : a = b := by cases a <;> cases b <;> cases h <;> rfl

theorem storage_val {a b : ValType} : Spec.Storagetype_sub C a.toStorageType b.toStorageType ↔ Spec.Valtype_sub C a b := by
  constructor
  · intro h
    generalize e : a.toStorageType = s at h
    generalize e' : b.toStorageType = t at h
    cases h with
    | val h => rw [toStorageType_inj e, toStorageType_inj e']; exact h
    | pack => rename_i p _ _; cases p <;> cases a <;> cases e
  · exact .val

/-- A packed type is related to itself alone. -/
theorem packed_left {p : PackType} {t : StorageType} : Spec.Storagetype_sub C p.toStorageType t ↔ t = p.toStorageType := by
  refine ⟨fun h => ?_, fun h => by subst h; exact .pack .mk⟩
  generalize e : p.toStorageType = s at h
  cases h with
  | val => rename_i a b _; cases p <;> cases a <;> cases e
  | pack h => cases h; exact e ▸ rfl

theorem packed_right {p : PackType} {t : StorageType} : Spec.Storagetype_sub C t p.toStorageType ↔ t = p.toStorageType := by
  refine ⟨fun h => ?_, fun h => by subst h; exact .pack .mk⟩
  generalize e : p.toStorageType = s at h
  cases h with
  | val => rename_i a b _; cases p <;> cases b <;> cases e
  | pack h => cases h; exact e ▸ rfl

theorem toStorageType_subst (t : ValType) (σ : Subst) : t.toStorageType.subst σ = (t.subst σ).toStorageType := by cases t <;> rfl

theorem packed_subst (p : PackType) (σ : Subst) : p.toStorageType.subst σ = p.toStorageType := by cases p <;> rfl

/-! ## Fields, structures and functions -/

theorem field_parts {m m' : Option Mut} {a b : StorageType} :
    Spec.Fieldtype_sub C (.mk m a) (.mk m' b) ↔ m = m' ∧ Spec.Storagetype_sub C a b ∧ (m = some .MUT → Spec.Storagetype_sub C b a) := by
  constructor
  · intro h
    cases h with
    | const h => exact ⟨rfl, h, fun e => by cases e⟩
    | var h h' => exact ⟨rfl, h, fun _ => h'⟩
  · rintro ⟨rfl, h, h'⟩
    cases m with
    | none => exact .const h
    | some u => cases u; exact .var h (h' rfl)

/-- A structure is below one with fewer fields or as many, each below that at its place. -/
theorem struct_parts {as bs : List FieldType} : Spec.Comptype_sub C (.STRUCT as) (.STRUCT bs) ↔ bs.length ≤ as.length ∧ ∀ a b, (a, b) ∈ as.zip bs → Spec.Fieldtype_sub C a b := by
  constructor
  · intro h
    cases h with
    | struct l h =>
      refine ⟨by simp [l], fun a b m => h a b ?_⟩
      have : bs = bs ++ [] := by simp
      rw [this, List.zip_append l] at m
      simpa using m
  · rintro ⟨l, h⟩
    have e : as.take bs.length ++ as.drop bs.length = as := List.take_append_drop _ _
    rw [← e]
    refine .struct (by simp [l]) fun a b m => h a b ?_
    have : (as.take bs.length ++ as.drop bs.length).zip (bs ++ []) = (as.take bs.length).zip bs ++ (as.drop bs.length).zip [] := List.zip_append (by simp [l])
    rw [e, List.append_nil] at this
    rw [this]
    simp [m]

theorem array_parts {a b : FieldType} : Spec.Comptype_sub C (.ARRAY a) (.ARRAY b) ↔ Spec.Fieldtype_sub C a b := ⟨fun h => by cases h with | array h => exact h, .array⟩

theorem results_parts {as bs : List ValType} : Spec.Resulttype_sub C as bs ↔ as.length = bs.length ∧ ∀ a b, (a, b) ∈ as.zip bs → Spec.Valtype_sub C a b :=
  ⟨fun h => by cases h with | mk l h => exact ⟨l, h⟩, fun ⟨l, h⟩ => .mk l h⟩

theorem func_parts {as as' bs bs' : List ValType} : Spec.Comptype_sub C (.FUNC as as') (.FUNC bs bs') ↔ Spec.Resulttype_sub C bs as ∧ Spec.Resulttype_sub C as' bs' :=
  ⟨fun h => by cases h with | func h h' => exact ⟨h, h'⟩, fun ⟨h, h'⟩ => .func h h'⟩

/-! ## From one context to another one

Two composite types can be compared in one context, and what they become by other substitutions in another one. If what holds of any two heap types in them in the first context holds in the second one, it holds of
the composite types, too (`comp_carry`). -/

theorem valuesSubst_eq (σ : Subst) : (ts : List ValType) → valuesSubst ts σ = ts.map (·.subst σ)
  | [] => rfl
  | t :: ts => by simp only [valuesSubst, valuesSubst_eq σ ts, List.map_cons]

theorem fieldsSubst_eq (σ : Subst) : (ts : List FieldType) → fieldsSubst ts σ = ts.map (·.subst σ)
  | [] => rfl
  | t :: ts => by simp only [fieldsSubst, fieldsSubst_eq σ ts, List.map_cons]

section
variable {C' : Context} {σ τ σ' τ' : Subst} {P Q : HeapType → Prop}

/-- What is to be known of two heap types: that the one is below the other in the second context if it is in the first one. -/
def Carries (C C' : Context) (P Q : HeapType → Prop) (σ τ σ' τ' : Subst) : Prop := ∀ p q, P p → Q q → Spec.Heaptype_sub C (p.subst σ) (q.subst τ) → Spec.Heaptype_sub C' (p.subst σ') (q.subst τ')

theorem val_carry (all : Carries C C' P Q σ τ σ' τ') {a b : ValType} (ha : a.Every P) (hb : b.Every Q) (h : Spec.Valtype_sub C (a.subst σ) (b.subst τ)) :
    Spec.Valtype_sub C' (a.subst σ') (b.subst τ') := by
  rcases val_cases.mp h with e | ⟨e, n_⟩ | ⟨n, p, n', q, e, e', l, s⟩
  · cases a <;> first | exact .bot | cases e
  · have plain {t : ValType} (k : ∀ n ht, t ≠ .REF n ht) (ρ : Subst) : t.subst ρ = t := by cases t <;> first | rfl | exact absurd rfl (k _ _)
    have na : ∀ n ht, a ≠ .REF n ht := by rintro n ht rfl; exact n_ _ _ rfl
    have nb : ∀ n ht, b ≠ .REF n ht := by rintro n ht rfl; exact n_ _ _ e
    rw [plain na, plain nb] at e
    subst e
    rw [plain na, plain na]
    exact val_cases.mpr (.inr (.inl ⟨rfl, na⟩))
  · cases a <;> first | cases e | skip
    cases b <;> first | cases e' | skip
    exact val_cases.mpr (.inr (.inr ⟨_, _, _, _, rfl, rfl, l, all _ _ ha hb s⟩))

theorem storage_carry (all : Carries C C' P Q σ τ σ' τ') {a b : StorageType} (ha : a.Every P) (hb : b.Every Q) (h : Spec.Storagetype_sub C (a.subst σ) (b.subst τ)) :
    Spec.Storagetype_sub C' (a.subst σ') (b.subst τ') := by
  rcases storage_cases a with ⟨a, rfl⟩ | ⟨p, rfl⟩
  · rcases storage_cases b with ⟨b, rfl⟩ | ⟨p, rfl⟩
    · rw [toStorageType_subst, toStorageType_subst, storage_val] at h ⊢
      exact val_carry all (by cases a <;> first | exact ha | trivial) (by cases b <;> first | exact hb | trivial) h
    · rw [packed_subst, packed_right, toStorageType_subst] at h
      cases p <;> cases a <;> cases h
  · rw [packed_subst, packed_left] at h ⊢
    have : b.subst τ' = b := by cases b <;> first | rfl | (cases p <;> cases h)
    have own : b.subst τ = b := by cases b <;> first | rfl | (cases p <;> cases h)
    rw [this, ← own, h]

theorem field_carry (all : Carries C C' P Q σ τ σ' τ') (back : Carries C C' Q P τ σ τ' σ') {a b : FieldType} (ha : a.Every P) (hb : b.Every Q)
    (h : Spec.Fieldtype_sub C (a.subst σ) (b.subst τ)) : Spec.Fieldtype_sub C' (a.subst σ') (b.subst τ') := by
  obtain ⟨m, a⟩ := a
  obtain ⟨m', b⟩ := b
  obtain ⟨e, h, h'⟩ := field_parts.mp h
  exact field_parts.mpr ⟨e, storage_carry all ha hb h, fun e => storage_carry back hb ha (h' e)⟩

theorem mem_zip_map {α β γ δ : Type} (f : α → γ) (g : β → δ) {as : List α} {bs : List β} {c : γ} {d : δ} (h : (c, d) ∈ (as.map f).zip (bs.map g)) :
    ∃ a b, (a, b) ∈ as.zip bs ∧ c = f a ∧ d = g b := by
  rw [List.zip_map] at h
  obtain ⟨⟨a, b⟩, m, e⟩ := List.mem_map.mp h
  cases e
  exact ⟨a, b, m, rfl, rfl⟩

theorem results_carry (all : Carries C C' P Q σ τ σ' τ') {as bs : List ValType} (ha : ∀ t ∈ as, t.Every P) (hb : ∀ t ∈ bs, t.Every Q)
    (h : Spec.Resulttype_sub C (valuesSubst as σ) (valuesSubst bs τ)) : Spec.Resulttype_sub C' (valuesSubst as σ') (valuesSubst bs τ') := by
  simp only [valuesSubst_eq] at h ⊢
  obtain ⟨l, h⟩ := results_parts.mp h
  refine results_parts.mpr ⟨by simpa using l, fun c d m => ?_⟩
  obtain ⟨a, b, m', rfl, rfl⟩ := mem_zip_map _ _ m
  refine val_carry all (ha a (List.of_mem_zip m').1) (hb b (List.of_mem_zip m').2) (h _ _ ?_)
  rw [List.zip_map]; exact List.mem_map_of_mem (f := Prod.map (·.subst σ) (·.subst τ)) m'

/-- Composite types that are below each other are of one kind. -/
theorem kind_of_sub {a b : CompType} (h : Spec.Comptype_sub C a b) : (∃ as bs, a = .STRUCT as ∧ b = .STRUCT bs) ∨ (∃ x y, a = .ARRAY x ∧ b = .ARRAY y) ∨ ∃ as as' bs bs', a = .FUNC as as' ∧ b = .FUNC bs bs' := by
  cases h with
  | struct => exact .inl ⟨_, _, rfl, rfl⟩
  | array => exact .inr (.inl ⟨_, _, rfl, rfl⟩)
  | func => exact .inr (.inr ⟨_, _, _, _, rfl, rfl⟩)

/-- spec 016 FR9: from one context to another one a comparison of composite types goes with that of the heap types in them, both ways. -/
theorem comp_carry (all : Carries C C' P Q σ τ σ' τ') (back : Carries C C' Q P τ σ τ' σ') {a b : CompType} (ha : a.Every P) (hb : b.Every Q)
    (h : Spec.Comptype_sub C (a.subst σ) (b.subst τ)) : Spec.Comptype_sub C' (a.subst σ') (b.subst τ') := by
  rcases kind_of_sub h with ⟨as, bs, e, e'⟩ | ⟨x, y, e, e'⟩ | ⟨as, as', bs, bs', e, e'⟩ <;> cases a <;> first | cases e | skip
  all_goals cases b <;> first | cases e' | skip
  · rename_i as bs
    simp only [CompType.subst, fieldsSubst_eq] at h ⊢
    obtain ⟨l, h⟩ := struct_parts.mp h
    refine struct_parts.mpr ⟨by simpa using l, fun c d m => ?_⟩
    obtain ⟨a, b, m', rfl, rfl⟩ := mem_zip_map _ _ m
    refine field_carry all back (ha a (List.of_mem_zip m').1) (hb b (List.of_mem_zip m').2) (h _ _ ?_)
    rw [List.zip_map]; exact List.mem_map_of_mem (f := Prod.map (·.subst σ) (·.subst τ)) m'
  · exact array_parts.mpr (field_carry all back ha hb (array_parts.mp h))
  · obtain ⟨h, h'⟩ := func_parts.mp h
    exact func_parts.mpr ⟨results_carry back hb.1 ha.1 h, results_carry all ha.2 hb.2 h'⟩

end

end Wasm.Types
