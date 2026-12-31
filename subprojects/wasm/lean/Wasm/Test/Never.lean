import Wasm.Gen.Clauses
import Wasm.Unrolled

/-!
# What cannot become of a clause

The generator's list of what no example shows has reasons that are not found by it, but written down (`NEVER` in
`crates/wasm-gen/src/lean/hand.rs`). Each is proved here (spec 016 FR1).
-/

namespace Wasm.Test

/-! ## Conditions that always hold -/

/-- spec 016 FR1: the second clause of `$imin_` and `$imax_` holds wherever the first does not. -/
theorem min_and_max_are_whole (N : Nat) (i_1 i_2 : iN N) :
    (¬i_1.toNat ≤ i_2.toNat → i_1.toNat > i_2.toNat) ∧ (¬i_1.toNat ≥ i_2.toNat → i_1.toNat < i_2.toNat) := by omega

theorem allocfuncs_addresses {s s' : Store} {dts : List DefType} {codes : List FuncCode} {mis : List ModuleInst} {fas : List FuncAddr}
    (h : Spec.allocfuncs s dts codes mis = some (s', fas)) : fas = (List.range dts.length).map fun i => s.FUNCS.length + i := by
  induction dts generalizing s codes mis s' fas with
  | nil => cases codes <;> cases mis <;> simp_all [Spec.allocfuncs]
  | cons dt dts ih =>
    cases codes with
    | nil => simp [Spec.allocfuncs] at h
    | cons code codes =>
      cases mis with
      | nil => simp [Spec.allocfuncs] at h
      | cons mi mis =>
        simp only [Spec.allocfuncs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨s'', rest⟩, next, _, rfl⟩ := h
        have := ih next
        simp only [Spec.allocfunc, List.length_append, List.length_cons, List.length_nil] at this
        subst this
        simp only [Spec.allocfunc, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero, List.cons_append,
          List.nil_append, List.cons.injEq, true_and]
        exact List.map_congr_left fun i _ => by simp; omega

theorem alloctags_FUNCS (s : Store) (jts : List TagType) : (Spec.alloctags s jts).1.FUNCS = s.FUNCS := by
  induction jts generalizing s with
  | nil => rfl
  | cons jt jts ih => simp only [Spec.alloctags]; rw [ih]; rfl

theorem allocmem_FUNCS (s : Store) (mt : MemType) : (Spec.allocmem s mt).1.FUNCS = s.FUNCS := by
  obtain ⟨_, ⟨_, _⟩, share?⟩ := mt
  rcases share? with _ | ⟨⟨⟩⟩ <;> rfl

theorem allocmems_FUNCS (s : Store) (mts : List MemType) : (Spec.allocmems s mts).1.FUNCS = s.FUNCS := by
  induction mts generalizing s with
  | nil => rfl
  | cons mt mts ih => simp only [Spec.allocmems]; rw [ih, allocmem_FUNCS]

theorem allocglobals_FUNCS {s s' : Store} {gts : List GlobalType} {vals : List Val} {gas : List GlobalAddr}
    (h : Spec.allocglobals s gts vals = some (s', gas)) : s'.FUNCS = s.FUNCS := by
  induction gts generalizing s vals gas with
  | nil => cases vals <;> simp_all [Spec.allocglobals]
  | cons gt gts ih =>
    cases vals with
    | nil => simp [Spec.allocglobals] at h
    | cons val vals =>
      simp only [Spec.allocglobals, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨s'', rest⟩, next, rfl, _⟩ := h
      exact (ih next).trans rfl

theorem alloctables_FUNCS {s s' : Store} {tts : List TableType} {refs : List Ref} {tas : List TableAddr}
    (h : Spec.alloctables s tts refs = some (s', tas)) : s'.FUNCS = s.FUNCS := by
  induction tts generalizing s refs tas with
  | nil => cases refs <;> simp_all [Spec.alloctables]
  | cons tt tts ih =>
    cases refs with
    | nil => simp [Spec.alloctables] at h
    | cons ref refs =>
      simp only [Spec.alloctables, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨s'', rest⟩, next, rfl, _⟩ := h
      exact (ih next).trans rfl

theorem allocdatas_FUNCS {s s' : Store} {oks : List DataType} {bss : List (List Byte)} {das : List DataAddr}
    (h : Spec.allocdatas s oks bss = some (s', das)) : s'.FUNCS = s.FUNCS := by
  induction oks generalizing s bss das with
  | nil => cases bss <;> simp_all [Spec.allocdatas]
  | cons ok oks ih =>
    cases bss with
    | nil => simp [Spec.allocdatas] at h
    | cons bs bss =>
      simp only [Spec.allocdatas, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨s'', rest⟩, next, rfl, _⟩ := h
      exact (ih next).trans rfl

theorem allocelems_FUNCS {s s' : Store} {rts : List ElemType} {refss : List (List Ref)} {eas : List ElemAddr}
    (h : Spec.allocelems s rts refss = some (s', eas)) : s'.FUNCS = s.FUNCS := by
  induction rts generalizing s refss eas with
  | nil => cases refss <;> simp_all [Spec.allocelems]
  | cons rt rts ih =>
    cases refss with
    | nil => simp [Spec.allocelems] at h
    | cons refs refss =>
      simp only [Spec.allocelems, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨s'', rest⟩, next, rfl, _⟩ := h
      exact (ih next).trans rfl

/-- spec 016 FR1: `$allocmodule` asks that the functions get the addresses after those of the store, and they always do. -/
theorem functions_get_the_next_addresses {s s_2 s_4 s_5 s_6 s_7 : Store} {jts gts vals gas mts tts refs tas oks bss das rts refss eas dts codes mis fas}
    (globals : Spec.allocglobals (Spec.alloctags s jts).1 gts vals = some (s_2, gas))
    (tables : Spec.alloctables (Spec.allocmems s_2 mts).1 tts refs = some (s_4, tas)) (datas : Spec.allocdatas s_4 oks bss = some (s_5, das))
    (elems : Spec.allocelems s_5 rts refss = some (s_6, eas)) (funcs : Spec.allocfuncs s_6 dts codes mis = some (s_7, fas)) :
    fas = (List.range dts.length).map fun i => s.FUNCS.length + i := by
  rw [allocfuncs_addresses funcs, allocelems_FUNCS elems, allocdatas_FUNCS datas, alloctables_FUNCS tables, allocmems_FUNCS,
    allocglobals_FUNCS globals, alloctags_FUNCS]

/-! ## Substitutions -/

theorem mapM_defined {α β : Type} (f : α → Option β) (xs : List α) (h : ∀ x ∈ xs, ∃ y, f x = some y) :
    ∃ ys : List β, xs.mapM f = some ys ∧ ys.length = xs.length := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨ys, hys, length⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨y :: ys, by simp [hy, hys], by simp [length]⟩

/-- spec 016 FR1: the condition of `$unrolldt` is always defined: a recursive type is unrolled with one variable for each type in it. -/
theorem unrollrt_defined (rt : RecType) : ∃ rt', Spec.unrollrt rt = some rt' := by
  obtain ⟨sts⟩ := rt
  obtain ⟨ys, hys, _⟩ := mapM_defined (fun st => Spec.subst_subtype st ((List.range sts.length).map TypeVar.REC)
    ((List.range sts.length).map fun i => TypeUse.DEF (RecType.REC sts) i)) sts
    fun st _ => Types.subst_subtype_isSome st _ _ (by simp)
  exact ⟨RecType.REC ys, by simp only [Spec.unrollrt, hys]; rfl⟩

/-- The variables for the types of a module are there while an index can count them. -/
theorem variables_defined (n : Nat) (h : n ≤ 2 ^ 32) :
    ∃ tvs, ((List.range n).mapM fun i => do let c ← uN.mk? 32 i; some (TypeVar.IDX c)) = some tvs ∧ tvs.length = n := by
  obtain ⟨tvs, h, length⟩ := mapM_defined (fun i => do let c ← uN.mk? 32 i; some (TypeVar.IDX c)) (List.range n) fun i hi => by
    have : i < 2 ^ 32 := Nat.lt_of_lt_of_le (List.mem_range.mp hi) h
    exact ⟨TypeVar.IDX (BitVec.ofNat 32 i), by simp only [uN.mk?, this, ite_true]; rfl⟩
  exact ⟨tvs, h, by simpa using length⟩

theorem subst_all_deftype_defined (dt : DefType) (tus : List TypeUse) (h : tus.length ≤ 2 ^ 32) :
    ∃ dt', Spec.subst_all_deftype dt tus = some dt' := by
  obtain ⟨tvs, htvs, same⟩ := variables_defined tus.length h
  obtain ⟨rt, n⟩ := dt
  obtain ⟨rt', hrt⟩ := Types.subst_rectype_isSome rt tvs tus same
  exact ⟨DefType.DEF rt' n, by unfold Spec.subst_all_deftype; rw [htvs]; simp [Spec.subst_deftype, hrt]⟩

/-- spec 016 FR1: the condition of `$clos_deftypes`, and with it those of `$clos_valtype`, `$clos_deftype`, `$clos_tagtype`,
`$clos_externtype` and `$clos_moduletype`, is defined for up to 2^32 types. -/
theorem clos_deftypes_defined (dts : List DefType) (h : dts.length ≤ 2 ^ 32) :
    ∃ dts', Spec.clos_deftypes dts = some dts' ∧ dts'.length = dts.length := by
  suffices rev : ∀ xs : List DefType, xs.length ≤ 2 ^ 32 → ∃ dts', Spec.clos_deftypes_rev xs = some dts' ∧ dts'.length = xs.length by
    obtain ⟨dts', h1, h2⟩ := rev dts.reverse (by simpa using h)
    exact ⟨dts', h1, by simpa using h2⟩
  intro xs
  induction xs with
  | nil => exact fun _ => ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    intro length
    rw [List.length_cons] at length
    obtain ⟨ys, hys, same⟩ := ih (by omega)
    obtain ⟨y, hy⟩ := subst_all_deftype_defined x (ys.map DefType.toTypeUse) (by simp only [List.length_map]; omega)
    exact ⟨ys ++ [y], by simp [Spec.clos_deftypes_rev, hys, hy], by simp [same]⟩

theorem subst_all_deftypes_defined (dts : List DefType) (tus : List TypeUse) (h : tus.length ≤ 2 ^ 32) :
    ∃ dts', Spec.subst_all_deftypes dts tus = some dts' ∧ dts'.length = dts.length := by
  induction dts with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons dt dts ih =>
    obtain ⟨y, hy⟩ := subst_all_deftype_defined dt tus h
    obtain ⟨ys, hys, same⟩ := ih
    exact ⟨y :: ys, by simp [Spec.subst_all_deftypes, hy, hys], by simp [same]⟩

theorem rolldt_defined (x : TypeIdx) (sts : List SubType) (h : x.toNat + sts.length ≤ 2 ^ 32) :
    ∃ dts, Spec.rolldt x (RecType.REC sts) = some dts ∧ dts.length = sts.length := by
  obtain ⟨tvs, htvs, same⟩ := mapM_defined (fun i => do let c ← uN.mk? 32 (x.toNat + i); some (TypeVar.IDX c)) (List.range sts.length)
    fun i hi => by
      have : x.toNat + i < 2 ^ 32 := by have := List.mem_range.mp hi; omega
      exact ⟨TypeVar.IDX (BitVec.ofNat 32 (x.toNat + i)), by simp only [uN.mk?, this, ite_true]; rfl⟩
  obtain ⟨ys, hys, length⟩ := mapM_defined (fun st => Spec.subst_subtype st tvs ((List.range sts.length).map TypeUse.REC)) sts
    fun st _ => Types.subst_subtype_isSome st _ _ (by simpa using same)
  have each : (fun st => do let tvs ← (List.range sts.length).mapM fun i => do let c ← uN.mk? 32 (x.toNat + i); some (TypeVar.IDX c)
                            Spec.subst_subtype st tvs ((List.range sts.length).map TypeUse.REC)) =
      fun st => Spec.subst_subtype st tvs ((List.range sts.length).map TypeUse.REC) := by
    funext st; rw [htvs]; rfl
  exact ⟨(List.range ys.length).map fun i => DefType.DEF (RecType.REC ys) i, by unfold Spec.rolldt Spec.rollrt; dsimp only; rw [each, hys]; rfl,
    by simp [length]⟩

/-- How many types the type definitions of a module have in them. -/
def typeCount (types : List TypeDef) : Nat := (types.map fun type => match type.rectype with | RecType.REC sts => sts.length).sum

/-- spec 016 FR1: the condition of `$alloctypes` is defined for fewer than 2^32 types. -/
theorem alloctypes_defined (types : List TypeDef) (h : typeCount types < 2 ^ 32) :
    ∃ dts, Spec.alloctypes types = some dts ∧ dts.length = typeCount types := by
  suffices rev : ∀ xs : List TypeDef, typeCount xs < 2 ^ 32 → ∃ dts, Spec.alloctypes_rev xs = some dts ∧ dts.length = typeCount xs by
    have same : typeCount types.reverse = typeCount types := by simp [typeCount, List.sum_reverse]
    obtain ⟨dts, h1, h2⟩ := rev types.reverse (by rw [same]; exact h)
    exact ⟨dts, h1, h2.trans same⟩
  intro xs
  induction xs with
  | nil => exact fun _ => ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨⟨sts⟩⟩ := x
    intro small
    have count : typeCount (TypeDef.TYPE (RecType.REC sts) :: xs) = sts.length + typeCount xs := by simp [typeCount]
    rw [count] at small
    obtain ⟨ys, hys, length⟩ := ih (by omega)
    have index : uN.mk? 32 ys.length = some (BitVec.ofNat 32 ys.length) := by simp only [uN.mk?]; exact ite_eq_left (by omega)
    have value : (BitVec.ofNat 32 ys.length).toNat = ys.length := by simp; omega
    obtain ⟨more, hmore, l1⟩ := rolldt_defined (BitVec.ofNat 32 ys.length) sts (by omega)
    obtain ⟨last, hlast, l2⟩ := subst_all_deftypes_defined more (ys.map DefType.toTypeUse) (by simp only [List.length_map]; omega)
    exact ⟨ys ++ last, by simp [Spec.alloctypes_rev, hys, index, hmore, hlast], by simp [count]; omega⟩

/-! ## Arguments that are too large for the evaluator -/

/-- spec 016 FR1: the condition of `$growtable` is undefined where the table would get 2^64 elements or more. -/
theorem growing_too_far (table : TableInst) (r : Ref) : Spec.growtable table (2 ^ 64) r = none := by
  have : uN.mk? 64 (table.REFS.length + 2 ^ 64) = none := ite_eq_right (by omega)
  unfold Spec.growtable
  rw [this]
  rfl

/-- spec 016 FR7: whether a memory is shared always has an answer, also where there is no memory; and what is not shared is what release 3.0 has. -/
theorem is_shared_defined (z : State) (x : MemIdx) : (Spec.is_shared z x).isSome ∧
    (Spec.is_shared z x = some true ↔ ∃ a mi, (Spec.fof z).MODULE.MEMS[x.toNat]? = some a ∧ (Spec.sof z).MEMS[a]? = some mi ∧ mi.TYPE.share? = some .SHARED) := by
  unfold Spec.is_shared
  split <;> simp_all

end Wasm.Test
