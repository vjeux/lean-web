import Wasm.Steps.Plain
import Wasm.Validation.Correct

/-!
# Types of references as it runs

(spec 016 FR16)
-/

namespace Wasm.Machine

open Steps Types Validation

/-- The empty context is one that matching can be asked in. -/
theorem ready_empty : Ready Embed.empty [] := ⟨valid_empty, closures_empty, rfl, fun _ _ e => by simp [Embed.empty] at e⟩

/-- A closed heap type: valid in the empty context, and one that matching can be asked about. -/
abbrev ClosedHeap (a : HeapType) : Prop := Closed Embed.empty [] a

/-- The types of what is in a store are closed, and what each stands for is of its kind. -/
structure TypesIn (s : Store) : Prop where
  funcs : ∀ (a : Nat) (f : Function), s.funcs[a]? = some f → ClosedHeap f.type.toHeapType ∧ ∃ as bs, expand f.type = some (.FUNC as bs)
  structs : ∀ (a : Nat) (i : Struct), s.structs[a]? = some i → ClosedHeap i.type.toHeapType ∧ ∃ fts, expand i.type = some (.STRUCT fts)
  arrays : ∀ (a : Nat) (i : Arr), s.arrays[a]? = some i → ClosedHeap i.type.toHeapType ∧ ∃ ft, expand i.type = some (.ARRAY ft)

variable {s : Store}

theorem closed_typeOf (t : TypesIn s) {r : Ref} {n : Option Null} {a : HeapType} (h : typeOfRef s r = some (.REF n a)) : ClosedHeap a := by
  cases r with
  | REF_NULL_ADDR | REF_I31_NUM _ | REF_HOST_ADDR _ => cases h; exact closed_abstract rfl
  | REF_STRUCT_ADDR x => simp only [typeOfRef, Option.map_eq_some_iff] at h; obtain ⟨i, e, h⟩ := h; cases h; exact (t.structs _ _ e).1
  | REF_ARRAY_ADDR x => simp only [typeOfRef, Option.map_eq_some_iff] at h; obtain ⟨i, e, h⟩ := h; cases h; exact (t.arrays _ _ e).1
  | REF_FUNC_ADDR x => simp only [typeOfRef, Option.map_eq_some_iff] at h; obtain ⟨i, e, h⟩ := h; cases h; exact (t.funcs _ _ e).1
  | REF_EXN_ADDR x => simp only [typeOfRef, Option.map_eq_some_iff] at h; obtain ⟨i, e, h⟩ := h; cases h; exact closed_abstract rfl
  | REF_EXTERN r =>
    simp only [typeOfRef] at h
    split at h <;> cases h
    exact closed_abstract rfl

/-- A defined type is below `any` if it stands for a structure or an array. -/
theorem def_any {dt : DefType} (c : ClosedHeap dt.toHeapType) : Spec.Heaptype_sub Embed.empty dt.toHeapType .ANY ↔ isAny dt.toHeapType = true := by
  have := matchesRef_iff ready_empty (n := none) (n' := none) c (closed_abstract (cs := []) (C := Embed.empty) (a := .ANY) rfl)
  have same : matchesRef (.REF none dt.toHeapType) (.REF none .ANY) = isAny dt.toHeapType := by
    obtain ⟨rt, i⟩ := dt
    simp only [matchesRef, DefType.toHeapType, matchesHeap, isAny]
    cases expand ⟨rt, i⟩ with
    | none => rfl
    | some ct => cases ct <;> rfl
  rw [same] at this
  rw [this]
  exact ⟨.nonnull, fun h => by cases h with | nonnull h => exact h⟩

/-- The type that the machine has for a reference is one that the rules give it. -/
theorem typeOf_ok (t : TypesIn s) {r : Ref} {rt : RefType} (h : typeOfRef s r = some rt) : Spec.Ref_ok s.spec r rt := by
  cases r with
  | REF_NULL_ADDR => cases h; exact .null
  | REF_I31_NUM _ => cases h; exact .i31
  | REF_HOST_ADDR _ => cases h; exact .host
  | REF_STRUCT_ADDR x => simp only [typeOfRef, Option.map_eq_some_iff] at h; obtain ⟨i, e, rfl⟩ := h; exact .struct (structinst := i.spec) (by simp [Store.spec, e]) rfl
  | REF_ARRAY_ADDR x => simp only [typeOfRef, Option.map_eq_some_iff] at h; obtain ⟨i, e, rfl⟩ := h; exact .array (arrayinst := i.spec) (by simp [Store.spec, e]) rfl
  | REF_FUNC_ADDR x => simp only [typeOfRef, Option.map_eq_some_iff] at h; obtain ⟨i, e, rfl⟩ := h; exact .func (funcinst := i.spec s.instances) (by simp [Store.spec, e]) rfl
  | REF_EXN_ADDR x => simp only [typeOfRef, Option.map_eq_some_iff] at h; obtain ⟨i, e, rfl⟩ := h; exact .exn (exn := i.spec) (by simp [Store.spec, e])
  | REF_EXTERN r =>
    simp only [typeOfRef] at h
    split at h
    · next inside =>
      cases h
      have any {dt : DefType} (c : ClosedHeap dt.toHeapType) (k : isAny dt.toHeapType = true) (ok : Spec.Ref_ok s.spec r (.REF none dt.toHeapType)) : Spec.Ref_ok s.spec r (.REF none .ANY) :=
        .sub ok (.mk (abstract_ok rfl)) (.nonnull ((def_any c).mpr k))
      cases r with
      | REF_I31_NUM _ => exact .extern (.sub .i31 (.mk (abstract_ok rfl)) (.nonnull (.trans (abstract_ok rfl) .i31_eq .eq_any))) (by simp)
      | REF_HOST_ADDR _ => exact .extern .host (by simp)
      | REF_STRUCT_ADDR a =>
        have less : a < s.structs.size := by simpa [typeOfRef.isInternal] using inside
        have e : s.structs[a]? = some s.structs[a] := Array.getElem?_eq_getElem less
        obtain ⟨c, fts, x⟩ := t.structs a _ e
        exact .extern (any c (by simp [DefType.toHeapType, isAny, x]) (.struct (structinst := (s.structs[a]).spec) (by simp [Store.spec, e]) rfl)) (by simp)
      | REF_ARRAY_ADDR a =>
        have less : a < s.arrays.size := by simpa [typeOfRef.isInternal] using inside
        have e : s.arrays[a]? = some s.arrays[a] := Array.getElem?_eq_getElem less
        obtain ⟨c, fts, x⟩ := t.arrays a _ e
        exact .extern (any c (by simp [DefType.toHeapType, isAny, x]) (.array (arrayinst := (s.arrays[a]).spec) (by simp [Store.spec, e]) rfl)) (by simp)
      | _ => cases inside
    · cases h

theorem reftype_refl {C : Wasm.Context} (rt : RefType) : Spec.Reftype_sub C rt rt := by
  obtain ⟨n, ht⟩ := rt
  cases n with
  | none => exact .nonnull .refl
  | some n => exact .null .refl

theorem reftype_trans {C : Wasm.Context} {a b c : RefType} (ok : Spec.Reftype_ok C b) (h : Spec.Reftype_sub C a b) (k : Spec.Reftype_sub C b c) : Spec.Reftype_sub C a c := by
  cases ok with
  | mk ok => cases h with
    | nonnull h => cases k with
      | nonnull k => exact .nonnull (.trans ok h k)
      | null k => exact .null (.trans ok h k)
    | null h => cases k with
      | null k => exact .null (.trans ok h k)

/-- What is not null, and of type `any`, is so inside. -/
theorem inside_of_any (t : TypesIn s) {r : Ref} {rt : RefType} (h : typeOfRef s r = some rt) (some_ : r ≠ .REF_NULL_ADDR) (sub : Spec.Reftype_sub Embed.empty rt (.REF none .ANY)) : typeOfRef.isInternal s r = true := by
  have below {a : HeapType} (c : ClosedHeap a) (k : Spec.Reftype_sub Embed.empty (.REF none a) (.REF none .ANY)) : matchesHeap a .ANY = true := by
    have := (matchesRef_iff ready_empty (n := none) (n' := none) c (closed_abstract (cs := []) (C := Embed.empty) (a := .ANY) rfl)).mpr k
    simpa [matchesRef] using this
  cases r with
  | REF_NULL_ADDR => exact (some_ rfl).elim
  | REF_I31_NUM _ | REF_HOST_ADDR _ => rfl
  | REF_STRUCT_ADDR a => simp only [typeOfRef, Option.map_eq_some_iff] at h; obtain ⟨i, e, rfl⟩ := h; simpa [typeOfRef.isInternal] using (Array.getElem?_eq_some_iff.mp e).1
  | REF_ARRAY_ADDR a => simp only [typeOfRef, Option.map_eq_some_iff] at h; obtain ⟨i, e, rfl⟩ := h; simpa [typeOfRef.isInternal] using (Array.getElem?_eq_some_iff.mp e).1
  | REF_FUNC_ADDR a =>
    simp only [typeOfRef, Option.map_eq_some_iff] at h
    obtain ⟨i, e, rfl⟩ := h
    obtain ⟨c, as, bs, x⟩ := t.funcs _ _ e
    have := below c sub
    simp [DefType.toHeapType, matchesHeap, x] at this
  | REF_EXN_ADDR a =>
    simp only [typeOfRef, Option.map_eq_some_iff] at h
    obtain ⟨i, e, rfl⟩ := h
    exact absurd (below (closed_abstract rfl) sub) (by decide)
  | REF_EXTERN r =>
    simp only [typeOfRef] at h
    split at h <;> cases h
    exact absurd (below (closed_abstract rfl) sub) (by decide)

/-- And every type that the rules give it is above this one. -/
theorem typeOf_all (t : TypesIn s) {r : Ref} {rt : RefType} (h : Spec.Ref_ok s.spec r rt) : Spec.Reftype_ok Embed.empty rt ∧ ∃ rt', typeOfRef s r = some rt' ∧ Spec.Reftype_ok Embed.empty rt' ∧ Spec.Reftype_sub Embed.empty rt' rt := by
  induction h with
  | null => exact ⟨.mk (abstract_ok rfl), _, rfl, .mk (abstract_ok rfl), reftype_refl _⟩
  | i31 => exact ⟨.mk (abstract_ok rfl), _, rfl, .mk (abstract_ok rfl), reftype_refl _⟩
  | host => exact ⟨.mk (abstract_ok rfl), _, rfl, .mk (abstract_ok rfl), reftype_refl _⟩
  | struct h k =>
    subst k
    simp only [Store.spec, List.getElem?_map, Array.getElem?_toList, Option.map_eq_some_iff] at h
    obtain ⟨i, e, rfl⟩ := h
    exact ⟨.mk (t.structs _ _ e).1.ok, .REF none i.type.toHeapType, by simp [typeOfRef, e], .mk (t.structs _ _ e).1.ok, reftype_refl _⟩
  | array h k =>
    subst k
    simp only [Store.spec, List.getElem?_map, Array.getElem?_toList, Option.map_eq_some_iff] at h
    obtain ⟨i, e, rfl⟩ := h
    exact ⟨.mk (t.arrays _ _ e).1.ok, .REF none i.type.toHeapType, by simp [typeOfRef, e], .mk (t.arrays _ _ e).1.ok, reftype_refl _⟩
  | func h k =>
    subst k
    simp only [Store.spec, List.getElem?_map, Array.getElem?_toList, Option.map_eq_some_iff] at h
    obtain ⟨i, e, rfl⟩ := h
    exact ⟨.mk (t.funcs _ _ e).1.ok, .REF none i.type.toHeapType, by simp [typeOfRef, e], .mk (t.funcs _ _ e).1.ok, reftype_refl _⟩
  | exn h =>
    simp only [Store.spec, List.getElem?_map, Array.getElem?_toList, Option.map_eq_some_iff] at h
    obtain ⟨i, e, rfl⟩ := h
    exact ⟨.mk (abstract_ok rfl), _, by simp [typeOfRef, e], .mk (abstract_ok rfl), reftype_refl _⟩
  | extern h no ih =>
    obtain ⟨_, rt', e', _, sub⟩ := ih
    have := inside_of_any t e' no sub
    exact ⟨.mk (abstract_ok rfl), _, by simp [typeOfRef, this], .mk (abstract_ok rfl), reftype_refl _⟩
  | sub h ok k ih =>
    obtain ⟨ok', rt', e', ok'', sub⟩ := ih
    exact ⟨ok, rt', e', ok'', reftype_trans ok' sub k⟩

theorem typeOf_least (t : TypesIn s) {r : Ref} {rt : RefType} (h : Spec.Ref_ok s.spec r rt) : ∃ rt', typeOfRef s r = some rt' ∧ Spec.Reftype_ok Embed.empty rt' ∧ Spec.Reftype_sub Embed.empty rt' rt := (typeOf_all t h).2

/-- spec 016 FR16: **whether a reference is of a closed type** is decided as the rules say. -/
theorem hasRefType_iff (t : TypesIn s) {r : Ref} {rt : RefType} (c : ClosedHeap rt.heaptype) : hasRefType s r rt = true ↔ Spec.Ref_ok s.spec r rt := by
  have below {rt' : RefType} (e : typeOfRef s r = some rt') : matchesRef rt' rt = true ↔ Spec.Reftype_sub Embed.empty rt' rt := by
    obtain ⟨n, a⟩ := rt'; obtain ⟨n', b⟩ := rt
    exact matchesRef_iff ready_empty (closed_typeOf t e) c
  constructor
  · intro h
    unfold hasRefType at h
    cases e : typeOfRef s r with
    | none => simp [e] at h
    | some rt' =>
      simp only [e, Option.map_some, Option.getD_some] at h
      exact .sub (typeOf_ok t e) (by obtain ⟨n, a⟩ := rt; exact .mk c.ok) ((below e).mp h)
  · intro h
    obtain ⟨rt', e, _, sub⟩ := typeOf_least t h
    simp [hasRefType, e, (below e).mpr sub]

/-! ## The types of an instance -/

/-- An instance has the definitions of its module's types, closed, and what each stands for. -/
structure TypesOf (i : Instance) : Prop where
  small : i.types.size ≤ 2 ^ 32
  closed : ∀ (x : Nat) (dt : DefType), i.types[x]? = some dt → ClosedHeap dt.toHeapType
  shapes : ∀ x : Nat, i.shapes[x]? = (i.types[x]?).bind expand

/-- The source puts the definitions in for the indices, and the machine looks them up. -/
theorem inst_reftype_eq {i : Instance} (t : TypesOf i) (rt : RefType) : Spec.inst_reftype i.spec rt = some (.REF rt.null? (rt.heaptype.subst (closing i.types.toList))) := by
  obtain ⟨n, ht⟩ := rt
  unfold Spec.inst_reftype Spec.subst_all_reftype
  simp only [Option.bind_eq_bind, Instance.spec]
  exact subst_all_any (g := fun σ => RefType.REF n (ht.subst σ)) (fun tvs tus h => by simp only [Spec.subst_reftype, subst_heaptype_eq ht h, Option.bind_eq_bind, Option.bind_some]) (by simpa using t.small)

/-- spec 016 FR16: **whether a reference is of a type that the module writes** is decided as the rules say. -/
theorem isOf_iff {c : Config} (s : TypesIn c.store) (t : TypesOf c.frame.home) {r : Ref} {rt : RefType} (w : SyntaxOnly rt.heaptype) :
    c.isOf r rt = true ↔ ∃ rt', Spec.inst_reftype c.frame.home.spec rt = some rt' ∧ Spec.Ref_ok c.store.spec r rt' := by
  rw [inst_reftype_eq t]
  simp only [Option.some.injEq, exists_eq_left']
  obtain ⟨n, ht⟩ := rt
  simp only at w
  rcases w with a | ⟨y, rfl⟩
  · have close : closeHeap c.frame.home.types ht = some ht := by cases ht <;> first | rfl | cases a
    have stays : ht.subst (closing c.frame.home.types.toList) = ht := by cases ht <;> first | rfl | cases a
    simp only [Config.isOf, closeRef, close, Option.map_some, stays]
    exact hasRefType_iff s (closed_abstract a)
  · cases e : c.frame.home.types[y.toNat]? with
    | some dt =>
      have inst : (HeapType.IDX y).subst (closing c.frame.home.types.toList) = dt.toHeapType := by
        simp only [HeapType.subst, closing, Array.getElem?_toList, e, Option.map_some, Option.getD_some]
        obtain ⟨_, _⟩ := dt; rfl
      simp only [Config.isOf, closeRef, closeHeap, e, Option.map_some, inst]
      exact hasRefType_iff s (rt := .REF n dt.toHeapType) (t.closed _ _ e)
    | none =>
      have inst : (HeapType.IDX y).subst (closing c.frame.home.types.toList) = .IDX y := by
        simp only [HeapType.subst, closing, Array.getElem?_toList, e, Option.map_none, Option.getD_none]; rfl
      simp only [Config.isOf, closeRef, closeHeap, e, Option.map_none, inst, Bool.false_eq_true, false_iff]
      intro ok
      have valid : Spec.Reftype_ok Embed.empty (.REF n (.IDX y)) := by
        generalize h : RefType.REF n (.IDX y) = rt at ok
        cases ok with
        | sub _ ok _ => subst h; exact ok
        | struct _ _ => cases h
        | array _ _ => cases h
        | func _ _ => cases h
        | _ => cases h
      cases valid with
      | mk ok =>
        generalize h : HeapType.IDX y = ht at ok
        cases ok with
        | abs => rename_i x; cases x <;> cases h
        | typeuse ok =>
          rename_i tu
          cases tu with
          | IDX x => cases ok with | typeidx e => simp [Embed.empty] at e
          | _ => cases h
        | bot => cases h

end Wasm.Machine
