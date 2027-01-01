import Wasm.Below
import Wasm.Closing

/-!
# The keys of a context's types

The closure of a definition tells it apart from others: the rules take two for the same exactly when their closures are equal (`keys`), and what they are made of are closures again, by `unrolldt_subst`. With
them `Below` is what the rules derive (`heaptype_sub_iff`; spec 016 FR9).
-/

namespace Wasm.Types

variable {C : Context}

/-- The closure of each heap type, with the closures of the context's types for the indices. -/
def closeAt (cs : List DefType) (a : HeapType) : HeapType := a.subst (closing cs)

theorem closeAt_def (cs : List DefType) (d : DefType) : closeAt cs d.toHeapType = (d.subst (closing cs)).toHeapType := by obtain ⟨rt, i⟩ := d; rfl

theorem closeAt_use (cs : List DefType) (tu : TypeUse) : closeAt cs tu.toHeapType = (tu.subst (closing cs)).toHeapType := TypeUse.toHeapType_subst _ _

theorem toHeapType_inj {a b : DefType} (h : a.toHeapType = b.toHeapType) : a = b := by obtain ⟨⟩ := a; obtain ⟨⟩ := b; cases h; rfl

/-- What a context's closures are: those of the specification, each that of the type at its index. -/
structure Closures (C : Context) (cs : List DefType) : Prop where
  small : cs.length ≤ 2 ^ 32
  clos : Spec.clos_deftypes C.TYPES = some cs
  each : cs = C.TYPES.map (·.subst (closing cs))

theorem Closures.clos_deftype {cs : List DefType} (h : Closures C cs) (d : DefType) : Spec.clos_deftype C d = some (d.subst (closing cs)) := by
  simp only [Spec.clos_deftype, h.clos, Option.bind_eq_bind, Option.bind_some, subst_all_deftype_eq d h.small]

theorem Closures.index {cs : List DefType} (h : Closures C cs) {x : TypeIdx} {d : DefType} (e : C.TYPES[x.toNat]? = some d) : cs[x.toNat]? = some (d.subst (closing cs)) := by
  have : (C.TYPES.map (·.subst (closing cs)))[x.toNat]? = some (d.subst (closing cs)) := by rw [List.getElem?_map, e]; rfl
  rwa [← h.each] at this

theorem Closures.unknown {cs : List DefType} (h : Closures C cs) {x : TypeIdx} (e : C.TYPES[x.toNat]? = none) : cs[x.toNat]? = none := by
  have : (C.TYPES.map (·.subst (closing cs)))[x.toNat]? = none := by rw [List.getElem?_map, e]; rfl
  rwa [← h.each] at this

/-- The definition of a heap type, closed: the unrolled definition with every index closed. -/
theorem unroll_close {cs : List DefType} (h : Closures C cs) (a : HeapType) (n : ∀ i, a ≠ .REC i) :
    (Spec.unrollht_ C a).map (·.subst (closing cs)) = match closeAt cs a with | .DEF rt i => Spec.unrolldt ⟨rt, i⟩ | _ => none := by
  have own (d : DefType) : (Spec.unrolldt d).map (·.subst (closing cs)) = Spec.unrolldt (d.subst (closing cs)) := (unrolldt_subst d (closing_apart cs) fun _ => rfl).symm
  cases a with
  | DEF rt i => exact own ⟨rt, i⟩
  | REC i => exact absurd rfl (n i)
  | IDX x =>
    cases e : C.TYPES[x.toNat]? with
    | none =>
      have : closeAt cs (.IDX x) = .IDX x := by simp [closeAt, HeapType.subst, closing, h.unknown e, TypeUse.toHeapType]
      rw [this]; simp [Spec.unrollht_, e]
    | some d =>
      have : closeAt cs (.IDX x) = (d.subst (closing cs)).toHeapType := by
        simp only [closeAt, HeapType.subst, closing, h.index e, Option.map_some, Option.getD_some]
        obtain ⟨rt, i⟩ := d; rfl
      rw [this, show Spec.unrollht_ C (.IDX x) = Spec.unrolldt d by simp [Spec.unrollht_, e], own]
      obtain ⟨rt, i⟩ := d; rfl
  | _ => rfl

/-- spec 016 FR9: closures are keys. -/
def keys {cs : List DefType} (h : Closures C cs) : Keys C where
  key := closeAt cs
  abstract_ a e := by cases a <;> first | rfl | cases e
  recursive _ := rfl
  index x d e := by
    simp only [closeAt, HeapType.subst, closing, h.index e, Option.map_some, Option.getD_some]
    obtain ⟨rt, i⟩ := d; rfl
  unknown x e := by simp [closeAt, HeapType.subst, closing, h.unknown e, TypeUse.toHeapType]
  defined d := ⟨_, closeAt_def cs d⟩
  above a b f tus ct k e := by
    by_cases r : ∃ i, b = .REC i
    · obtain ⟨i, rfl⟩ := r
      -- a recursive index is its own key, and no other type has it
      have : a = .REC i := by
        cases a with
        | REC j => exact k
        | IDX x =>
          simp only [closeAt, HeapType.subst, closing] at k
          cases g : cs[x.toNat]? with
          | none => simp [g, TypeUse.toHeapType] at k
          | some d => obtain ⟨rt, i⟩ := d; simp [g, TypeUse.toHeapType, DefType.toTypeUse] at k
        | _ => cases k
      subst this
      exact ⟨f, tus, ct, e, rfl, fun tu m => ⟨tu, m, rfl⟩⟩
    · have nb : ∀ i, b ≠ .REC i := fun i h => r ⟨i, h⟩
      have na : ∀ i, a ≠ .REC i := by
        rintro i rfl
        have := unroll_close h b nb
        rw [← k, e] at this
        cases this
      have := unroll_close h a na
      rw [k, ← unroll_close h b nb, e] at this
      obtain ⟨⟨f', tus', ct'⟩, un, same⟩ := Option.map_eq_some_iff.mp this
      simp only [SubType.subst, SubType.SUB.injEq, usesSubst_eq] at same
      obtain ⟨_, uses, shape⟩ := same
      refine ⟨f', tus', ct', un, ?_, fun tu m => ?_⟩
      · rw [← shapeOf_subst ct' (closing cs), ← shapeOf_subst ct (closing cs), shape]
      · have : tu.subst (closing cs) ∈ tus'.map (·.subst (closing cs)) := by rw [uses]; exact List.mem_map_of_mem (f := fun tu : TypeUse => tu.subst (closing cs)) m
        obtain ⟨tu', m', e'⟩ := List.mem_map.mp this
        exact ⟨tu', m', by rw [closeAt_use, closeAt_use, e']⟩
  closed a b c ha hb := by
    rw [h.clos_deftype] at ha hb
    rw [closeAt_def, closeAt_def, Option.some.inj ha, Option.some.inj hb]
  equal a b k := by
    rw [closeAt_def, closeAt_def] at k
    exact .def_ (.refl (h.clos_deftype b) (by rw [h.clos_deftype, toHeapType_inj k]))

/-- A type of such a context names only those before it. -/
theorem names_before (h : ValidTypes C) (i : Nat) (d : DefType) (m : C.TYPES[i]? = some d) (σ τ : Subst) (a : Subst.Agree i σ τ) : d.subst σ = d.subst τ := by
  obtain ⟨C', n, le, t, _, ok⟩ := h.types i d m
  exact agree_of_valid ok σ τ ⟨fun x l => a.1 x (by rw [t, List.length_take] at l; omega), a.2⟩

/-- Where the types of a context are valid and no more than an index can count, they have closures. -/
theorem closures (h : ValidTypes C) (small : C.TYPES.length ≤ 2 ^ 32) : ∃ cs, Closures C cs := by
  obtain ⟨cs, clos, each⟩ := closing_types C.TYPES small (names_before h)
  exact ⟨cs, by rw [each]; simpa using small, clos, each⟩

/-- spec 016 FR9: where the types of a context are valid the rules derive of two valid heap types exactly what `Below` says, which has no rule for transitivity. -/
theorem heaptype_sub_iff (h : ValidTypes C) {cs : List DefType} (k : Closures C cs) {a b : HeapType} (ha : Spec.Heaptype_ok C a) (hb : Spec.Heaptype_ok C b) :
    Spec.Heaptype_sub C a b ↔ Below (keys k) a b :=
  have c := chainedContext h
  ⟨fun s => below_of_sub s _ c (chained_of_ok c ha) (chained_of_ok c hb), fun s => sub_of_below c (goodRecs h) s (chained_of_ok c ha) (chained_of_ok c hb)⟩

end Wasm.Types
