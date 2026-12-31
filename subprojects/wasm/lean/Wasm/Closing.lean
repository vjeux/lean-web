import Wasm.Commute

/-!
# The closure of a context's types

A valid type names only types that its context has (`agree_of_valid`). So the closure of the `x`th type of a context, which the specification makes from the closures before it, is that type with every index
closed, and one substitution closes all types of a context (`closing_type`; spec 016 FR9).
-/

namespace Wasm

/-- Substitutions that do the same with the first `n` types, and with recursive indices. -/
def Subst.Agree (n : Nat) (σ τ : Subst) : Prop := (∀ x : TypeIdx, x.toNat < n → σ (.IDX x) = τ (.IDX x)) ∧ ∀ j, σ (.REC j) = τ (.REC j)

theorem Subst.Agree.inner {n : Nat} {σ τ : Subst} (h : Subst.Agree n σ τ) : Subst.Agree n σ.inner τ.inner := ⟨h.1, fun _ => rfl⟩

namespace Types

theorem valuesSubst_congr {σ τ : Subst} : (ts : List ValType) → (∀ t ∈ ts, t.subst σ = t.subst τ) → valuesSubst ts σ = valuesSubst ts τ
  | [], _ => rfl
  | t :: ts, h => by simp only [valuesSubst, h t (by simp), valuesSubst_congr ts fun u m => h u (by simp [m])]

theorem fieldsSubst_congr {σ τ : Subst} : (ts : List FieldType) → (∀ t ∈ ts, t.subst σ = t.subst τ) → fieldsSubst ts σ = fieldsSubst ts τ
  | [], _ => rfl
  | t :: ts, h => by simp only [fieldsSubst, h t (by simp), fieldsSubst_congr ts fun u m => h u (by simp [m])]

/-- What a valid defined type becomes by a substitution depends only on the types that its context has, and on recursive indices. -/
theorem agree_of_valid {C : Context} {d : DefType} (h : Spec.Deftype_ok C d) : ∀ σ τ, Subst.Agree C.TYPES.length σ τ → d.subst σ = d.subst τ := by
  apply Spec.Deftype_ok.rec (motive_1 := fun C ht _ => ∀ σ τ, Subst.Agree C.TYPES.length σ τ → ht.subst σ = ht.subst τ)
    (motive_2 := fun C rt _ => ∀ σ τ, Subst.Agree C.TYPES.length σ τ → rt.heaptype.subst σ = rt.heaptype.subst τ)
    (motive_3 := fun C t _ => ∀ σ τ, Subst.Agree C.TYPES.length σ τ → t.subst σ = t.subst τ) (motive_4 := fun C tu _ => ∀ σ τ, Subst.Agree C.TYPES.length σ τ → tu.subst σ = tu.subst τ)
    (motive_5 := fun C ts _ => ∀ σ τ, Subst.Agree C.TYPES.length σ τ → valuesSubst ts σ = valuesSubst ts τ)
    (motive_6 := fun C ft _ => ∀ σ τ, Subst.Agree C.TYPES.length σ τ → ft.subst σ = ft.subst τ) (motive_7 := fun C zt _ => ∀ σ τ, Subst.Agree C.TYPES.length σ τ → zt.subst σ = zt.subst τ)
    (motive_8 := fun C ct _ => ∀ σ τ, Subst.Agree C.TYPES.length σ τ → ct.subst σ = ct.subst τ) (motive_9 := fun C st _ _ => ∀ σ τ, Subst.Agree C.TYPES.length σ τ → st.subst σ = st.subst τ)
    (motive_10 := fun C rt _ _ => ∀ sts, rt = .REC sts → ∀ σ τ, Subst.Agree C.TYPES.length σ τ → subtypesSubst sts σ = subtypesSubst sts τ)
    (motive_11 := fun C d _ => ∀ σ τ, Subst.Agree C.TYPES.length σ τ → d.subst σ = d.subst τ) (motive_12 := fun _ _ _ _ => True) (motive_13 := fun _ _ _ _ => True)
    (motive_14 := fun _ _ _ _ => True) (motive_15 := fun _ _ _ _ => True) (motive_16 := fun _ _ _ _ => True) (motive_17 := fun _ _ _ _ => True) (motive_18 := fun _ _ _ _ => True)
    (motive_19 := fun _ _ _ _ => True) (t := h)
  all_goals first | (intros; exact True.intro) | skip
  · intro C a σ τ _; cases a <;> rfl
  · intro C tu _ ih σ τ a; rw [TypeUse.toHeapType_subst, TypeUse.toHeapType_subst, ih σ τ a]
  · intro C σ τ _; rfl
  · intro C ht _ _ ih σ τ a; exact ih σ τ a
  · intro C nt _ σ τ _; cases nt <;> rfl
  · intro C vt _ σ τ _; cases vt; rfl
  · rintro C ⟨null?, ht⟩ _ ih σ τ a; simp only [RefType.toValType, ValType.subst, show ht.subst σ = ht.subst τ from ih σ τ a]
  · intro C σ τ _; rfl
  · intro C x dt e σ τ a; exact a.1 x (List.getElem?_eq_some_iff.mp e).1
  · intro C j _ _ σ τ a; exact a.2 j
  · rintro C ⟨rt, i⟩ _ ih σ τ a; simp only [DefType.toTypeUse, TypeUse.subst, show rt.subst σ = rt.subst τ from congrArg DefType.rectype (ih σ τ a)]
  · intro C ts _ ih σ τ a; exact valuesSubst_congr ts fun t m => ih t m σ τ a
  · intro C zt _ _ ih σ τ a; simp only [FieldType.subst, ih σ τ a]
  · intro C t _ ih σ τ a
    have := ih σ τ a
    cases t <;> simp_all [ValType.toStorageType, StorageType.subst, ValType.subst]
  · intro C pt _ σ τ _; cases pt <;> rfl
  · intro C fts _ ih σ τ a; simp only [CompType.subst, fieldsSubst_congr fts fun t m => ih t m σ τ a]
  · intro C ft _ ih σ τ a; simp only [CompType.subst, ih σ τ a]
  · intro C ts us _ _ ih₁ ih₂ σ τ a; simp only [CompType.subst, ih₁ σ τ a, ih₂ σ τ a]
  · intro C tus ct _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ _ σ τ a
    simp only [SubType.subst, usesSubst_eq, ih₂ σ τ a, List.map_congr_left fun tu m => ih₁ tu m σ τ a]
  · intro C i sts e σ τ _; cases e; rfl
  · intro C st sts i _ _ ih₁ ih₂ all e σ τ a; cases e; simp only [List.singleton_append, subtypesSubst, ih₁ σ τ a, ih₂ sts rfl σ τ a]
  · intro C rt i n sts _ _ e _ ih σ τ a; subst e; simp only [DefType.subst, RecType.subst, ih sts rfl σ.inner τ.inner a.inner]

/-! ## The closures of all types -/

/-- The indices of types with these definitions in their places. -/
def closing (ds : List DefType) : Subst
  | .IDX x => (ds[x.toNat]?.map DefType.toTypeUse).getD (.IDX x)
  | .REC j => .REC j

theorem closing_apart (ds : List DefType) : (closing ds).IsApart := by
  intro x j e
  simp only [closing] at e
  cases h : ds[x.toNat]? with
  | none => simp [h] at e
  | some d => simp [h, DefType.toTypeUse] at e

theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) : (xs : List α) → (∀ x ∈ xs, f x = some (g x)) → xs.mapM f = some (xs.map g)
  | [], _ => rfl
  | x :: xs, h => by simp [List.mapM_cons, h x (by simp), mapM_some f g xs fun y m => h y (by simp [m])]

/-- The variables for `n` types. -/
theorem variables_eq {n : Nat} (h : n ≤ 2 ^ 32) :
    ((List.range n).mapM fun i => (uN.mk? 32 i).bind fun c => some (TypeVar.IDX c)) = some ((List.range n).map fun i => TypeVar.IDX (BitVec.ofNat 32 i)) :=
  mapM_some _ _ _ fun i m => by
    have : i < 2 ^ 32 := Nat.lt_of_lt_of_le (List.mem_range.mp m) h
    simp [uN.mk?, this]

theorem look_variables (f : Nat → TypeUse) (tv : TypeVar) : (is : List Nat) → (∀ i ∈ is, i < 2 ^ 32) →
    look (is.map fun i => TypeVar.IDX (BitVec.ofNat 32 i)) (is.map f) tv = match tv with | .IDX x => if x.toNat ∈ is then f x.toNat else .IDX x | .REC j => .REC j
  | [], _ => by cases tv <;> rfl
  | i :: is, h => by
    rw [List.map_cons, List.map_cons, look_cons, look_variables f tv is fun j m => h j (by simp [m])]
    cases tv with
    | REC j => rfl
    | IDX x =>
      have : (TypeVar.IDX x = TypeVar.IDX (BitVec.ofNat 32 i)) ↔ x.toNat = i := by
        rw [TypeVar.IDX.injEq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h i (by simp))]
      by_cases e : x.toNat = i <;> simp [this, e]

/-- `Spec.subst_all_deftype` with definitions for the indices. -/
theorem subst_all_deftype_eq (d : DefType) {ds : List DefType} (h : ds.length ≤ 2 ^ 32) : Spec.subst_all_deftype d (ds.map DefType.toTypeUse) = some (d.subst (closing ds)) := by
  unfold Spec.subst_all_deftype
  simp only [List.length_map, Option.bind_eq_bind]
  rw [variables_eq h, Option.bind_some]
  have e : ds.map DefType.toTypeUse = (List.range ds.length).map fun i => (ds[i]?.map DefType.toTypeUse).getD (.REC 0) := by
    apply List.ext_getElem? fun i => ?_
    by_cases l : i < ds.length <;> simp [l]
  rw [e, subst_deftype_eq d (by simp)]
  congr 2
  funext tv
  rw [look_variables _ _ _ fun i m => Nat.lt_of_lt_of_le (List.mem_range.mp m) h]
  cases tv with
  | REC j => rfl
  | IDX x => by_cases l : x.toNat < ds.length <;> simp [closing, l]

theorem clos_deftypes_snoc (ds : List DefType) (d : DefType) (cs : List DefType) (h : Spec.clos_deftypes ds = some cs) (small : ds.length ≤ 2 ^ 32) (len : cs.length = ds.length) :
    Spec.clos_deftypes (ds ++ [d]) = some (cs ++ [d.subst (closing cs)]) := by
  unfold Spec.clos_deftypes at h ⊢
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, Spec.clos_deftypes_rev, h, Option.bind_eq_bind, Option.bind_some,
    subst_all_deftype_eq d (len ▸ small)]

/-- spec 016 FR9: the closures that the specification makes of the types of a context, one after the other, are what one substitution makes of all: the one that puts them in the place of the indices. -/
theorem closing_types : (ds : List DefType) → ds.length ≤ 2 ^ 32 → (∀ (i : Nat) (d : DefType), ds[i]? = some d → ∃ C, C.TYPES = ds.take i ∧ Spec.Deftype_ok C d) →
    ∃ cs, Spec.clos_deftypes ds = some cs ∧ cs = ds.map (·.subst (closing cs)) := by
  suffices rev : ∀ n, ∀ ds : List DefType, ds.length = n → ds.length ≤ 2 ^ 32 → (∀ (i : Nat) (d : DefType), ds[i]? = some d → ∃ C, C.TYPES = ds.take i ∧ Spec.Deftype_ok C d) →
      ∃ cs, Spec.clos_deftypes ds = some cs ∧ cs = ds.map (·.subst (closing cs)) from fun ds => rev _ ds rfl
  intro n
  induction n with
  | zero => intro ds e _ _; obtain rfl := List.length_eq_zero_iff.mp e; exact ⟨[], rfl, rfl⟩
  | succ n ih =>
    intro ds e small ok
    obtain ⟨ds, d, rfl⟩ : ∃ xs x, ds = xs ++ [x] := by
      rcases List.eq_nil_or_concat ds with rfl | ⟨xs, x, h⟩
      · simp at e
      · exact ⟨xs, x, by simpa using h⟩
    have length : ds.length = n := by simpa using e
    have before : ∀ (i : Nat) (d' : DefType), ds[i]? = some d' → ∃ C, C.TYPES = ds.take i ∧ Spec.Deftype_ok C d' := by
      intro i d' m
      have l : i < ds.length := (List.getElem?_eq_some_iff.mp m).1
      obtain ⟨C, t, h⟩ := ok i d' (by rw [List.getElem?_append_left l]; exact m)
      exact ⟨C, by rw [t, List.take_append_of_le_length (by omega)], h⟩
    obtain ⟨cs, closed, eq⟩ := ih ds length (by simp at small; omega) before
    have len : cs.length = ds.length := by rw [eq]; simp
    refine ⟨_, clos_deftypes_snoc ds d cs closed (by simp at small; omega) len, ?_⟩
    have more (i : Nat) (d' : DefType) (m : (ds ++ [d])[i]? = some d') : d'.subst (closing cs) = d'.subst (closing (cs ++ [d.subst (closing cs)])) := by
      obtain ⟨C, t, h⟩ := ok i d' m
      refine agree_of_valid h _ _ ⟨fun x l => ?_, fun _ => rfl⟩
      have : x.toNat < cs.length := by
        have := (List.getElem?_eq_some_iff.mp m).1
        rw [t, List.length_take] at l; simp at this; omega
      simp [closing, List.getElem?_append_left this]
    rw [List.map_append, List.map_singleton, ← more ds.length d (by simp)]
    congr 1
    rw [← List.map_congr_left fun d' m => (more _ d' ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp (List.getElem?_of_mem m).choose_spec).1).trans (List.getElem?_of_mem m).choose_spec) : _)]
    exact eq

end Types

end Wasm
