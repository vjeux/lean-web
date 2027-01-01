import Wasm.Gen.ExecutionValues
import Wasm.Every
import Wasm.Matches
import Wasm.Soundness

/-!
# The types of a module

The theorems on matching ask that the types of a context are valid (`ValidTypes`), and that its closures are given (`Closures`). A module that is valid has such a context (`module_types`): each group of types is
rolled (`Spec.rolldt`), and is valid when it is unrolled. The array of closures that whoever checks or runs a module makes with `addType`, one group after the other, is that of the specification (`addType_spec`; spec 016 FR9).
-/

namespace Wasm.Types

/-! ## Rolling -/

/-- What rolling puts in the place of the indices of a group with `n` definitions that begins at `x`. -/
def rolling (x n : Nat) : Subst
  | .IDX y => if x ≤ y.toNat ∧ y.toNat < x + n then .REC (y.toNat - x) else .IDX y
  | .REC j => .REC j

theorem look_rolling (x n : Nat) (small : x + n ≤ 2 ^ 32) : look ((List.range n).map fun i => TypeVar.IDX (BitVec.ofNat 32 (x + i))) ((List.range n).map TypeUse.REC) = rolling x n := by
  suffices rev : ∀ is : List Nat, (∀ i ∈ is, x + i < 2 ^ 32) → ∀ tv, look (is.map fun i => TypeVar.IDX (BitVec.ofNat 32 (x + i))) (is.map TypeUse.REC) tv =
      match tv with | .IDX y => if x ≤ y.toNat ∧ y.toNat - x ∈ is then .REC (y.toNat - x) else .IDX y | .REC j => .REC j by
    funext tv
    rw [rev _ fun i m => by have := List.mem_range.mp m; omega]
    cases tv with
    | REC j => rfl
    | IDX y => simp only [rolling, List.mem_range]; congr 1; simp only [eq_iff_iff]; omega
  intro is
  induction is with
  | nil => intro _ tv; cases tv with
    | REC j => rfl
    | IDX y => simp only [List.not_mem_nil, and_false, ite_false]; rfl
  | cons i is ih =>
    intro h tv
    rw [List.map_cons, List.map_cons, look_cons, ih fun j m => h j (by simp [m])]
    cases tv with
    | REC j => rfl
    | IDX y =>
      have : (TypeVar.IDX y = TypeVar.IDX (BitVec.ofNat 32 (x + i))) ↔ y.toNat = x + i := by rw [TypeVar.IDX.injEq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h i (by simp))]
      simp only [this, List.mem_cons]
      by_cases e : y.toNat = x + i
      · simp [e]
      · have : ¬(x ≤ y.toNat ∧ y.toNat - x = i) := by omega
        by_cases l : x ≤ y.toNat
        · simp [e, l, show y.toNat - x ≠ i from fun h => this ⟨l, h⟩]
        · simp [e, l]

theorem rolling_variables (x : Idx) {n : Nat} (small : x.toNat + n ≤ 2 ^ 32) :
    ((List.range n).mapM fun i => (uN.mk? 32 (x.toNat + i)).bind fun c => some (TypeVar.IDX c)) = some ((List.range n).map fun i => TypeVar.IDX (BitVec.ofNat 32 (x.toNat + i))) :=
  mapM_some _ _ _ fun i m => by
    have : x.toNat + i < 2 ^ 32 := by have := List.mem_range.mp m; omega
    simp [uN.mk?, this]

/-- The definitions that a group of types gives: the group with its own indices rolled, and the number of each in it. It gives none if an index is too large. -/
theorem rolldt_eq (x : Idx) (sts : List SubType) : Spec.rolldt x (.REC sts) =
    if sts = [] ∨ x.toNat + sts.length ≤ 2 ^ 32 then some ((List.range sts.length).map fun i => ⟨.REC (sts.map (·.subst (rolling x.toNat sts.length))), i⟩) else none := by
  by_cases e : sts = []
  · subst e; rfl
  by_cases small : x.toNat + sts.length ≤ 2 ^ 32
  · have all : (sts.mapM fun st => ((List.range sts.length).mapM fun i => (uN.mk? 32 (x.toNat + i)).bind fun c => some (TypeVar.IDX c)).bind fun tvs =>
        Spec.subst_subtype st tvs ((List.range sts.length).map TypeUse.REC)) = some (sts.map (·.subst (rolling x.toNat sts.length))) :=
      mapM_some _ _ _ fun st _ => by rw [rolling_variables x small, Option.bind_some, subst_subtype_eq st (by simp), look_rolling _ _ small]
    simp only [Spec.rolldt, Spec.rollrt, Option.bind_eq_bind, all, Option.bind_some, List.length_map, e, small, false_or, ite_true]
  · obtain ⟨st, sts, rfl⟩ := List.exists_cons_of_ne_nil e
    have none_ : ((List.range (st :: sts).length).mapM fun i => (uN.mk? 32 (x.toNat + i)).bind fun c => some (TypeVar.IDX c)) = none := by
      have l : 2 ^ 32 - x.toNat < (st :: sts).length := by omega
      refine mapM_none (x := 2 ^ 32 - x.toNat) ?_ _ (List.mem_range.mpr l)
      have := x.isLt
      simp [uN.mk?, show x.toNat + (2 ^ 32 - x.toNat) = 2 ^ 32 by omega]
    simp only [Spec.rolldt, Spec.rollrt, Option.bind_eq_bind, List.mapM_cons, none_, Option.bind_none, e, small, or_self, ite_false]

/-! ## What the checks of a group say -/

/-- What a definition of a group has to be, with the types before and the group's own: `Spec.Subtype_ok`. -/
theorem group_types {C : Context} : {sts : List SubType} → {x : Idx} → Spec.Rectype_ok C (.REC sts) (.OK x) → ∀ (j : Nat) (st : SubType), sts[j]? = some st →
    ∃ y : Idx, y.toNat = x.toNat + j ∧ Spec.Subtype_ok C st (.OK y)
  | [], _, _, _, _, e => by simp at e
  | s :: sts, x, h, j, st, e => by
    have parts : Spec.Subtype_ok C s (.OK x) ∧ ∃ c : uN 32, uN.mk? 32 (x.toNat + 1) = some c ∧ Spec.Rectype_ok C (.REC sts) (.OK c) := by
      generalize r : RecType.REC (s :: sts) = rt at h
      cases h with
      | empty => cases r
      | cons a c b => cases r; exact ⟨a, _, c, b⟩
    cases j with
    | zero => obtain rfl : s = st := by simpa using e
              exact ⟨x, rfl, parts.1⟩
    | succ j =>
      obtain ⟨c, next, rest⟩ := parts.2
      obtain ⟨y, l, ok⟩ := group_types rest j st (by simpa using e)
      exact ⟨y, by rw [l, uN.mk?_eq_some.mp next]; omega, ok⟩

/-- A group ends before the last index that there is. -/
theorem group_ends {C : Context} : {sts : List SubType} → {x : Idx} → Spec.Rectype_ok C (.REC sts) (.OK x) → x.toNat + sts.length < 2 ^ 32
  | [], x, _ => x.isLt
  | s :: sts, x, h => by
    generalize r : RecType.REC (s :: sts) = rt at h
    cases h with
    | empty => cases r
    | @cons _ sts' _ _ _ next rest =>
      obtain ⟨_, rfl⟩ : s = _ ∧ sts = sts' := by simpa using r
      have := group_ends rest
      rw [uN.mk?_eq_some.mp next] at this
      simp only [List.length_cons]; omega

/-- And the other way round: where each type of a group is accepted, the group is. -/
theorem group_of_types {C : Context} : {sts : List SubType} → {x : Idx} → x.toNat + sts.length < 2 ^ 32 → (∀ (j : Nat) (st : SubType), sts[j]? = some st → ∀ y : Idx, y.toNat = x.toNat + j → Spec.Subtype_ok C st (.OK y)) →
    Spec.Rectype_ok C (.REC sts) (.OK x)
  | [], _, _, _ => .empty
  | s :: sts, x, l, h => by
    simp only [List.length_cons] at l
    have next : (BitVec.ofNat 32 (x.toNat + 1)).toNat = x.toNat + 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact .cons (h 0 s rfl x rfl) (uN.mk?_eq_some.mpr next) (group_of_types (by omega) fun j st e y at_ => h (j + 1) st e y (by omega))

/-! ## Sizes

A group that is rolled names older types, and a definition that is equal to one of its own can't be among them: closed, it would be a proper part of itself. So inside of the group two types are the same exactly if they
are outside of it. -/

theorem rectype_unrolling (rt : RecType) (own : RecType) (n : Nat) : rt.subst (unrolling own n) = rt := by
  obtain ⟨sts⟩ := rt
  simp only [RecType.subst, unrolling_inner, subtypesSubst_id]

/-! ## A group as a module has it written -/

/-- A heap type that a definition of a module names, where the context has `n` types with the group: an abstract type, or an index. A recursive index and a defined type stand in none that is written. -/
def IsWritten (n : Nat) (ht : HeapType) : Prop := isAbstract ht = true ∨ ∃ y : TypeIdx, ht = .IDX y ∧ y.toNat < n

/-- The definitions of a group that begins at `x`, with its own indices rolled. -/
def rolled (x : Nat) (sts : List SubType) : List SubType := sts.map (·.subst (rolling x sts.length))

/-- The defined types that it gives. -/
def defined (x : Nat) (sts : List SubType) : List DefType := (List.range sts.length).map fun i => ⟨.REC (rolled x sts), i⟩

theorem rolled_length (x : Nat) (sts : List SubType) : (rolled x sts).length = sts.length := by simp [rolled]

theorem defined_get {x : Nat} {sts : List SubType} {j : Nat} (h : j < sts.length) : (defined x sts)[j]? = some ⟨.REC (rolled x sts), j⟩ := by simp [defined, h]

theorem roll_new {x n : Nat} {y : TypeIdx} (l : x ≤ y.toNat) (l' : y.toNat < x + n) : (TypeUse.IDX y).subst (rolling x n) = .REC (y.toNat - x) := by
  simp only [TypeUse.subst, rolling, l, l', and_self, ite_true]

theorem roll_old {x n : Nat} {y : TypeIdx} (l : y.toNat < x) : (TypeUse.IDX y).subst (rolling x n) = .IDX y := by
  simp only [TypeUse.subst, rolling, Nat.not_le.mpr l, false_and, ite_false]

/-- The supertype at an index is not final, and is a structure, an array or a function like this type. -/
def IsLike (E : Context) (z : Idx) (ct : CompType) : Prop := ∃ d us ct', E.TYPES[z.toNat]? = some d ∧ Spec.unrolldt d = some (.SUB none us ct') ∧ shapeOf ct = shapeOf ct'

/-- The supertype at an index is not final, and this type is below it. -/
def IsUnder (E : Context) (z : Idx) (ct : CompType) : Prop := ∃ d us ct', E.TYPES[z.toNat]? = some d ∧ Spec.unrolldt d = some (.SUB none us ct') ∧ Spec.Comptype_sub E ct ct'

theorem IsUnder.like {E : Context} {z : Idx} {ct : CompType} (h : IsUnder E z ct) : IsLike E z ct := have ⟨d, us, ct', t, u, s⟩ := h; ⟨d, us, ct', t, u, shape_of_sub s⟩

/-- What is known of a written definition: it has one supertype at most, which stands before it, and `R` holds of the two. The check finds that step by step: first nothing more, then that both are alike, then that the one is below the other. -/
structure Checked (R : Idx → CompType → Prop) (E : Context) (y : Nat) (xs : List Idx) (ct : CompType) : Prop where
  one : xs.length ≤ 1
  ok : Spec.Comptype_ok E ct
  supers : ∀ z ∈ xs, z.toNat < y ∧ R z ct

theorem checked {E : Context} {st : SubType} {y : Idx} (h : Spec.Subtype_ok E st (.OK y)) : ∃ f xs ct, st = .SUB f (xs.map .IDX) ct ∧ Checked (IsUnder E) E y.toNat xs ct := by
  cases h with
  | @mk xs ct _ cts uss f one before len len' unroll ok sub =>
    refine ⟨f, xs, ct, rfl, one, ok, fun z m => ⟨before z m, ?_⟩⟩
    rcases xs with _ | ⟨z₀, _ | ⟨_, _⟩⟩
    · cases m
    · obtain ⟨ct₀, rfl⟩ := List.length_eq_one_iff.mp (by simpa using len)
      obtain ⟨us₀, rfl⟩ := List.length_eq_one_iff.mp (by simpa using len'.symm)
      obtain rfl : z = z₀ := by simpa using m
      obtain ⟨d, td, un⟩ := unroll ct₀ z us₀ (by simp)
      exact ⟨d, us₀, ct₀, td, un, sub ct₀ (by simp)⟩
    · simp at one

/-- What the rule asks for is no more. -/
theorem Checked.accepted {E : Context} {y : Idx} {f : Option Final} {xs : List Idx} {ct : CompType} (c : Checked (IsUnder E) E y.toNat xs ct) : Spec.Subtype_ok E (.SUB f (xs.map .IDX) ct) (.OK y) := by
  rcases xs with _ | ⟨z, _ | ⟨_, _⟩⟩
  · exact .mk (xs := []) (comptype's := []) (yyss := []) (by simp) (by simp) rfl rfl (by simp) c.ok (by simp)
  · obtain ⟨l, d, us, ct', td, un, sub⟩ := c.supers z (by simp)
    refine .mk (xs := [z]) (comptype's := [ct']) (yyss := [us]) (by simp) (fun w m => by rw [List.mem_singleton.mp m]; exact l) rfl rfl (fun a b c' m => ?_) c.ok fun a m => by rw [List.mem_singleton.mp m]; exact sub
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at m
    obtain ⟨rfl, rfl, rfl⟩ := m
    exact ⟨d, td, un⟩
  · have := c.one; simp at this

theorem IsWritten.rolled {x n : Nat} {ht : HeapType} (h : IsWritten (x + n) ht) : IsRolled x n (ht.subst (rolling x n)) := by
  rcases h with a | ⟨y, rfl, l⟩
  · left; cases ht <;> first | rfl | cases a
  · by_cases l' : x ≤ y.toNat
    · right; right
      exact ⟨y.toNat - x, congrArg TypeUse.toHeapType (roll_new l' l), by omega⟩
    · right; left
      exact ⟨y, congrArg TypeUse.toHeapType (roll_old (n := n) (by omega : y.toNat < x)), by omega⟩

/-! ## What a rolled group names -/

theorem use_inj {a b : TypeUse} (h : a.toHeapType = b.toHeapType) : a = b := by cases a <;> cases b <;> cases h <;> rfl

theorem abstract_subst {ht : HeapType} (h : isAbstract ht = true) (σ : Subst) : ht.subst σ = ht := by cases ht <;> first | rfl | cases h

theorem IsRolled.agree {x n : Nat} {ht : HeapType} (h : IsRolled x n ht) {σ τ : Subst} (a : Subst.Agree x σ τ) : ht.subst σ = ht.subst τ := by
  rcases h with h | ⟨y, rfl, l⟩ | ⟨j, rfl, _⟩
  · rw [abstract_subst h, abstract_subst h]
  · exact congrArg TypeUse.toHeapType (a.1 y l)
  · exact congrArg TypeUse.toHeapType (a.2 j)

/-- The definitions of a group name what `IsRolled` says, as their supertypes and in them. -/
def RolledGroup (x n : Nat) (sts : List SubType) : Prop := ∀ f tus ct, SubType.SUB f tus ct ∈ sts → (∀ tu ∈ tus, IsRolled x n tu.toHeapType) ∧ ct.Every (IsRolled x n)

/-- What a rolled group becomes by a substitution depends on what that does with the types before the group alone. -/
theorem RolledGroup.agree {x n : Nat} {sts : List SubType} (h : RolledGroup x n sts) {σ τ : Subst} (a : Subst.Agree x σ τ) : (RecType.REC sts).subst σ = (RecType.REC sts).subst τ := by
  simp only [RecType.subst, subtypesSubst_eq]
  refine congrArg RecType.REC (List.map_congr_left fun ⟨f, tus, ct⟩ m => ?_)
  obtain ⟨uses, types⟩ := h f tus ct m
  simp only [SubType.subst, usesSubst_eq, CompType.Every.subst_congr (types.imp fun _ r => r.agree a.inner)]
  refine congrArg (fun us => SubType.SUB f us _) (List.map_congr_left fun tu m' => use_inj ?_)
  rw [← TypeUse.toHeapType_subst, ← TypeUse.toHeapType_subst, (uses tu m').agree a.inner]

theorem closing_inner (cs : List DefType) : (closing cs).inner = closing cs := by funext tv; cases tv <;> rfl

/-- What a group names is smaller than the group, also when both are closed. -/
theorem named_size {sts : List SubType} {f : Option Final} {tus : List TypeUse} {ct : CompType} (m : SubType.SUB f tus ct ∈ sts) (cs : List DefType) :
    (∀ tu ∈ tus, sizeOf (tu.subst (closing cs)) < sizeOf ((RecType.REC sts).subst (closing cs))) ∧ ct.Every fun ht => sizeOf (ht.subst (closing cs)) < sizeOf ((RecType.REC sts).subst (closing cs)) := by
  have l := List.sizeOf_lt_of_mem (List.mem_map_of_mem (f := (·.subst (closing cs))) m)
  simp only [SubType.subst, usesSubst_eq, SubType.SUB.sizeOf_spec] at l
  simp only [RecType.subst, subtypesSubst_eq, closing_inner, RecType.REC.sizeOf_spec]
  constructor
  · intro tu m'
    have := List.sizeOf_lt_of_mem (List.mem_map_of_mem (f := (·.subst (closing cs))) m')
    omega
  · exact (ct.every_size (closing cs)).imp fun ht small => by omega

/-- What a closed definition names when it is unrolled is no larger than its group. -/
theorem unrolled_size {rt : RecType} {k : Nat} {f : Option Final} {us : List TypeUse} {ct : CompType} (h : Spec.unrolldt ⟨rt, k⟩ = some (.SUB f us ct)) :
    (∀ u ∈ us, ∀ rt' i, u.toHeapType = .DEF rt' i → sizeOf rt' ≤ sizeOf rt) ∧ ct.Every fun ht => ∀ rt' i, ht = .DEF rt' i → sizeOf rt' ≤ sizeOf rt := by
  obtain ⟨sts⟩ := rt
  rw [unrolldt_map] at h
  obtain ⟨⟨f', us', ct'⟩, get, e⟩ := Option.map_eq_some_iff.mp h
  simp only [SubType.subst, usesSubst_eq, SubType.SUB.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  have l := List.sizeOf_lt_of_mem (List.mem_of_getElem? get)
  simp only [SubType.SUB.sizeOf_spec] at l
  have whole : sizeOf (RecType.REC sts) = 1 + sizeOf sts := RecType.REC.sizeOf_spec sts
  -- what stands there: an index, a definition of the group itself, or a part of it
  have each (ht : HeapType) (small : sizeOf ht < sizeOf sts) (rt' : RecType) (i : Nat) (e : ht.subst (unrolling (.REC sts) sts.length) = .DEF rt' i) : sizeOf rt' ≤ sizeOf (RecType.REC sts) := by
    cases ht with
    | IDX y => rw [HeapType.subst, unrolling_idx] at e; cases e
    | REC j =>
      rw [HeapType.subst, unrolling_rec] at e
      split at e <;> cases e
      exact Nat.le_refl _
    | DEF rt₀ i₀ =>
      rw [HeapType.subst, rectype_unrolling] at e
      cases e
      rw [HeapType.DEF.sizeOf_spec] at small
      omega
    | _ => cases e
  constructor
  · intro u m rt' i e
    obtain ⟨u', m', rfl⟩ := List.mem_map.mp m
    have small := List.sizeOf_lt_of_mem m'
    have same : sizeOf u'.toHeapType = sizeOf u' := by cases u' <;> simp [TypeUse.toHeapType]
    exact each u'.toHeapType (by omega) rt' i (by rw [TypeUse.toHeapType_subst]; exact e)
  · refine CompType.Every.of_subst ((ct'.every_size TypeVar.toTypeUse).imp fun ht small => each ht ?_)
    rw [HeapType.subst_id, CompType.subst_id] at small
    omega

/-! ## A group behind other types -/

/-- A group of types behind those of `C`, which have the closures `cs`: `E` has them all, and in `D` the group is the recursive type around. -/
structure Group (R : Idx → CompType → Prop) (C D E : Context) (sts : List SubType) (cs : List DefType) : Prop where
  valid : ValidTypes C
  own : AsInAModule C
  closed : Closures C cs
  small : C.TYPES.length + sts.length ≤ 2 ^ 32
  types : D.TYPES = C.TYPES
  recs : D.RECS = rolled C.TYPES.length sts
  all : E.TYPES = C.TYPES ++ defined C.TYPES.length sts
  alone : C.RECS = []
  alone' : E.RECS = []
  ok : ∀ (j : Nat) (st : SubType), sts[j]? = some st → ∃ f xs ct, st = .SUB f (xs.map .IDX) ct ∧ Checked R E (C.TYPES.length + j) xs ct ∧ ct.Every (IsWritten (C.TYPES.length + sts.length))

section
variable {R : Idx → CompType → Prop} {C D E : Context} {sts : List SubType} {cs : List DefType}

theorem Group.imp {R' : Idx → CompType → Prop} (g : Group R C D E sts cs) (h : ∀ z ct, R z ct → R' z ct) : Group R' C D E sts cs :=
  { g with ok := fun j st e => have ⟨f, xs, ct, e', c, w⟩ := g.ok j st e; ⟨f, xs, ct, e', ⟨c.one, c.ok, fun z m => ⟨(c.supers z m).1, h z ct (c.supers z m).2⟩⟩, w⟩ }

theorem Group.like (g : Group (IsUnder E) C D E sts cs) : Group (IsLike E) C D E sts cs := g.imp fun _ _ => IsUnder.like

theorem Group.at_old (g : Group R C D E sts cs) {y : Nat} (l : y < C.TYPES.length) : E.TYPES[y]? = C.TYPES[y]? := by rw [g.all, List.getElem?_append_left l]

theorem Group.at_new (g : Group R C D E sts cs) {j : Nat} (l : j < sts.length) : E.TYPES[C.TYPES.length + j]? = some ⟨.REC (rolled C.TYPES.length sts), j⟩ := by
  rw [g.all, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, defined_get l]

/-- A definition of the rolled group, with what the check said of the one that is written. -/
theorem Group.rolled_at (g : Group R C D E sts cs) {j : Nat} {st : SubType} (e : D.RECS[j]? = some st) : j < sts.length ∧ ∃ f xs ct,
    st = .SUB f (xs.map fun z => (TypeUse.IDX z).subst (rolling C.TYPES.length sts.length)) (ct.subst (rolling C.TYPES.length sts.length)) ∧
      Checked R E (C.TYPES.length + j) xs ct ∧ ct.Every (IsWritten (C.TYPES.length + sts.length)) := by
  rw [g.recs, rolled, List.getElem?_map] at e
  obtain ⟨st₀, e₀, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨f, xs, ct, rfl, c, w⟩ := g.ok j st₀ e₀
  exact ⟨(List.getElem?_eq_some_iff.mp e₀).1, f, xs, ct, by simp only [SubType.subst, usesSubst_eq, List.map_map]; rfl, c, w⟩

/-- What the rolled group names is rolled. -/
theorem Group.names (g : Group R C D E sts cs) : RolledGroup C.TYPES.length sts.length (rolled C.TYPES.length sts) := by
  intro f tus ct m
  obtain ⟨j, e⟩ := List.getElem?_of_mem m
  obtain ⟨l, f', xs, ct', e', c, w⟩ := g.rolled_at (g.recs ▸ e)
  cases e'
  constructor
  · intro tu m
    obtain ⟨z, m', rfl⟩ := List.mem_map.mp m
    have := (c.supers z m').1
    exact IsWritten.rolled (ht := .IDX z) (.inr ⟨z, rfl, by omega⟩)
  · exact CompType.Every.of_subst (w.imp fun _ h => h.rolled)

/-! ### Closures -/

/-- The closures of all types. -/
def closures' (x : Nat) (sts : List SubType) (cs : List DefType) : List DefType := cs ++ (defined x sts).map (·.subst (closing cs))

theorem Group.cs_length (g : Group R C D E sts cs) : cs.length = C.TYPES.length := by rw [g.closed.each]; simp

theorem Group.new_agree (g : Group R C D E sts cs) : ∀ d ∈ defined C.TYPES.length sts, ∀ σ τ, Subst.Agree C.TYPES.length σ τ → d.subst σ = d.subst τ := by
  intro d m σ τ a
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp m
  simp only [DefType.subst, g.names.agree a]

/-- The closures of all types are those of the types before, and of the group by the same substitution. -/
theorem Group.closures (g : Group R C D E sts cs) : Closures E (closures' C.TYPES.length sts cs) where
  small := by have := g.small; simp [closures', g.cs_length, defined]; omega
  clos := by rw [g.all]; exact clos_append g.closed.clos g.cs_length _ (by have := g.small; simp [defined]; omega) g.new_agree
  each := by rw [g.all]; exact closing_append g.closed.each (names_before g.valid) _ g.new_agree

theorem Group.agree (g : Group R C D E sts cs) : Subst.Agree C.TYPES.length (closing cs) (closing (closures' C.TYPES.length sts cs)) :=
  ⟨fun y l => by simp [closing, closures', List.getElem?_append_left (g.cs_length ▸ l)], fun _ => rfl⟩

/-- The types before the group are the closures of `D`, too. -/
theorem Group.closures_inner (g : Group R C D E sts cs) : Closures D cs := ⟨g.closed.small, by rw [g.types]; exact g.closed.clos, by rw [g.types]; exact g.closed.each⟩

/-- The closed group. -/
def closedGroup (x : Nat) (sts : List SubType) (cs : List DefType) : RecType := (RecType.REC (rolled x sts)).subst (closing cs)

theorem Group.close_new (g : Group R C D E sts cs) {y : TypeIdx} (l : C.TYPES.length ≤ y.toNat) (l' : y.toNat < C.TYPES.length + sts.length) :
    closeAt (closures' C.TYPES.length sts cs) (.IDX y) = .DEF (closedGroup C.TYPES.length sts cs) (y.toNat - C.TYPES.length) := by
  have : (closures' C.TYPES.length sts cs)[y.toNat]? = some ⟨closedGroup C.TYPES.length sts cs, y.toNat - C.TYPES.length⟩ := by
    rw [closures', List.getElem?_append_right (by rw [g.cs_length]; exact l), g.cs_length, List.getElem?_map, defined_get (by omega)]
    rfl
  simp only [closeAt, HeapType.subst, closing, this, Option.map_some, Option.getD_some]; rfl

theorem Group.close_old (g : Group R C D E sts cs) {y : TypeIdx} (l : y.toNat < C.TYPES.length) : closeAt (closures' C.TYPES.length sts cs) (.IDX y) = closeAt cs (.IDX y) :=
  (congrArg TypeUse.toHeapType (g.agree.1 y l)).symm

/-! ### Chains in the larger context -/

theorem Group.extends_ (g : Group R C D E sts cs) : Extends E C := by
  intro ht st e
  cases ht with
  | IDX y =>
    obtain ⟨d, td, u⟩ := Option.bind_eq_some_iff.mp (show C.TYPES[y.toNat]?.bind Spec.unrolldt = _ from e)
    have l := (List.getElem?_eq_some_iff.mp td).1
    show E.TYPES[y.toNat]?.bind Spec.unrolldt = _
    rw [g.at_old l, td]; exact u
  | REC i => simp [Spec.unrollht_, g.alone] at e
  | DEF _ _ => exact e
  | _ => cases e

theorem Group.chained_old (g : Group R C D E sts cs) {y : Nat} {d : DefType} (e : C.TYPES[y]? = some d) : Chained E d.toHeapType := ((chainedContext g.valid).types y d e).mono g.extends_

/-- A definition of the group is valid beside the others: it has one supertype at most, which is an older type or one of the group before it. -/
theorem Group.good (g : Group (IsLike E) C D E sts cs) : ∀ (j : Nat) (st : SubType), D.RECS[j]? = some st → HasGoodSupers D j st := by
  intro j st e
  obtain ⟨l, f, xs, ct, rfl, c, w⟩ := g.rolled_at e
  refine ⟨by simpa using c.one, fun tu m => ?_⟩
  obtain ⟨z, m', rfl⟩ := List.mem_map.mp m
  obtain ⟨before, d, us, ct', td, un, sub⟩ := c.supers z m'
  by_cases old : z.toNat < C.TYPES.length
  · rw [roll_old old]
    refine ⟨rfl, us, ct', ?_, by rw [shapeOf_subst, sub]⟩
    show D.TYPES[z.toNat]?.bind Spec.unrolldt = _
    rw [g.types, ← g.at_old old, td]; exact un
  · obtain ⟨k, e'⟩ : ∃ k, z.toNat = C.TYPES.length + k := ⟨z.toNat - C.TYPES.length, by omega⟩
    have l' : k < sts.length := by omega
    rw [roll_new (by omega) (by omega)]
    rw [e', g.at_new l'] at td
    cases td
    rw [unrolldt_map] at un
    obtain ⟨⟨f₀, us₀, ct₀⟩, get, e₀⟩ := Option.map_eq_some_iff.mp un
    simp only [SubType.subst, usesSubst_eq, SubType.SUB.injEq] at e₀
    obtain ⟨rfl, rfl, rfl⟩ := e₀
    refine ⟨by simp [Spec.before]; omega, us₀, ct₀, ?_, by rw [shapeOf_subst, sub, shapeOf_subst]⟩
    show D.RECS[z.toNat - C.TYPES.length]? = _
    rw [g.recs, show z.toNat - C.TYPES.length = k by omega]; exact get

/-- No defined type is among the supertypes that the group names. -/
theorem Group.no_defined (g : Group R C D E sts cs) {j : Nat} {f : Option Final} {tus : List TypeUse} {ct : CompType} (e : D.RECS[j]? = some (.SUB f tus ct)) (d : DefType) : d.toTypeUse ∉ tus := by
  intro m
  rcases (g.names f tus ct (List.mem_of_getElem? (g.recs ▸ e))).1 _ m with h | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases d <;> cases h

theorem Group.chained_inner_old (g : Group R C D E sts cs) {y : Nat} {d : DefType} (e : D.TYPES[y]? = some d) : Chained D d.toHeapType := by
  have c := (chainedContext g.valid).types y d (g.types ▸ e)
  refine c.mono fun ht st u => ?_
  cases ht with
  | IDX y => show D.TYPES[y.toNat]?.bind Spec.unrolldt = _; rw [g.types]; exact u
  | REC i => simp [Spec.unrollht_, g.alone] at u
  | DEF _ _ => exact u
  | _ => cases u

/-- Inside of the group every type is chained. -/
theorem Group.chained_inner (g : Group (IsLike E) C D E sts cs) : ChainedContext D :=
  ⟨fun _ _ e => g.chained_inner_old e, chained_recs_of (fun _ _ e => g.chained_inner_old e) g.good fun _ _ _ _ e d m => absurd m (g.no_defined e d)⟩

/-- And so is each of its definitions outside. -/
theorem Group.chained_new (g : Group (IsLike E) C D E sts cs) {j : Nat} (l : j < sts.length) : Chained E (.DEF (.REC (rolled C.TYPES.length sts)) j) := by
  refine chained_of_group (C' := D) (R := []) (fun y d e => ?_) (by rw [g.recs, List.append_nil]) (fun y d e => g.chained_old (g.types ▸ e)) (fun k st e => g.good k st (by rw [g.recs]; exact e))
    (fun f tus ct m d md => ?_) j (by rw [rolled_length]; exact l)
  · have l := (List.getElem?_eq_some_iff.mp (g.types ▸ e)).1
    rw [g.at_old l, ← g.types]; exact e
  · obtain ⟨k, e⟩ := List.getElem?_of_mem m
    exact absurd md (g.no_defined (g.recs ▸ e) d)

theorem Group.chained_outer (g : Group (IsLike E) C D E sts cs) (y : Nat) (d : DefType) (e : E.TYPES[y]? = some d) : Chained E d.toHeapType := by
  by_cases l : y < C.TYPES.length
  · exact g.chained_old (g.at_old l ▸ e)
  · obtain ⟨k, rfl⟩ : ∃ k, y = C.TYPES.length + k := ⟨y - C.TYPES.length, by omega⟩
    have l' : k < sts.length := by
      have := (List.getElem?_eq_some_iff.mp e).1
      rw [g.all, List.length_append] at this; simp [defined] at this; omega
    rw [g.at_new l'] at e
    cases e
    exact g.chained_new l'

/-! ### Inside and outside -/

/-- A heap type outside of the group, and what it is inside: the same, or the recursive index of a definition of the group. An older type is smaller than the group when both are closed, for the group names it or what names it. -/
inductive Beside (C : Context) (sts : List SubType) (cs : List DefType) : HeapType → HeapType → Prop where
  | abstract_ {a : HeapType} (h : isAbstract a = true) : Beside C sts cs a a
  | index {y : TypeIdx} (old : y.toNat < C.TYPES.length) (small : ∀ rt i, closeAt cs (.IDX y) = .DEF rt i → sizeOf rt < sizeOf (closedGroup C.TYPES.length sts cs)) : Beside C sts cs (.IDX y) (.IDX y)
  | definition {z : Nat} {rt : RecType} {i : Nat} (at_ : C.TYPES[z]? = some ⟨rt, i⟩) (small : sizeOf (rt.subst (closing cs)) < sizeOf (closedGroup C.TYPES.length sts cs)) :
      Beside C sts cs (.DEF rt i) (.DEF rt i)
  | newIndex {y : TypeIdx} (l : C.TYPES.length ≤ y.toNat) (l' : y.toNat < C.TYPES.length + sts.length) : Beside C sts cs (.IDX y) (.REC (y.toNat - C.TYPES.length))
  | new {j : Nat} (l : j < sts.length) : Beside C sts cs (.DEF (.REC (rolled C.TYPES.length sts)) j) (.REC j)

/-- What an older definition names when it is unrolled is older, and as small. -/
theorem Group.old_parts (g : Group R C D E sts cs) {z : Nat} {rt : RecType} {i : Nat} (at_ : C.TYPES[z]? = some ⟨rt, i⟩) (small : sizeOf (rt.subst (closing cs)) < sizeOf (closedGroup C.TYPES.length sts cs))
    {f : Option Final} {tus : List TypeUse} {ct : CompType} (un : Spec.unrolldt ⟨rt, i⟩ = some (.SUB f tus ct)) :
    (∀ tu ∈ tus, Beside C sts cs tu.toHeapType tu.toHeapType) ∧ ct.Every fun ht => Beside C sts cs ht ht := by
  obtain ⟨x, own, i', e', here, l, each, names⟩ := g.own z _ at_
  cases e'
  have old : z < C.TYPES.length := (List.getElem?_eq_some_iff.mp at_).1
  -- the sizes, of the closed definition
  have closed : Spec.unrolldt ⟨(RecType.REC own).subst (closing cs), i⟩ = some ((SubType.SUB f tus ct).subst (closing cs)) := by
    have := unrolldt_subst ⟨.REC own, i⟩ (closing_apart cs) fun _ => rfl
    rw [un] at this; exact this
  simp only [SubType.subst, usesSubst_eq] at closed
  obtain ⟨sizes, sizes'⟩ := unrolled_size closed
  rw [unrolldt_map] at un
  obtain ⟨⟨f₀, us₀, ct₀⟩, get, e₀⟩ := Option.map_eq_some_iff.mp un
  simp only [SubType.subst, usesSubst_eq, SubType.SUB.injEq] at e₀
  obtain ⟨rfl, rfl, rfl⟩ := e₀
  obtain ⟨uses, types⟩ := names f₀ us₀ ct₀ (List.mem_of_getElem? get)
  have one (ht : HeapType) (r : IsRolled x own.length ht)
      (size : ∀ rt' k, (ht.subst (unrolling (.REC own) own.length)).subst (closing cs) = .DEF rt' k → sizeOf rt' ≤ sizeOf ((RecType.REC own).subst (closing cs))) :
      Beside C sts cs (ht.subst (unrolling (.REC own) own.length)) (ht.subst (unrolling (.REC own) own.length)) := by
    rcases r with h | ⟨y, rfl, ly⟩ | ⟨j, rfl, lj⟩
    · rw [abstract_subst h]; exact .abstract_ h
    · have same : (HeapType.IDX y).subst (unrolling (.REC own) own.length) = .IDX y := congrArg TypeUse.toHeapType (unrolling_idx _ _ _)
      rw [same] at size ⊢
      exact .index (by omega) fun rt' k e => Nat.lt_of_le_of_lt (size rt' k e) small
    · have same : (HeapType.REC j).subst (unrolling (.REC own) own.length) = .DEF (.REC own) j := by
        simp only [HeapType.subst, unrolling_rec, lj, ite_true, TypeUse.toHeapType]
      rw [same]
      exact .definition (each j lj) small
  constructor
  · intro tu m
    obtain ⟨u₀, m₀, rfl⟩ := List.mem_map.mp m
    rw [← TypeUse.toHeapType_subst]
    refine one _ (uses u₀ m₀) fun rt' k e => sizes _ (List.mem_map_of_mem m) rt' k ?_
    rw [← TypeUse.toHeapType_subst, ← TypeUse.toHeapType_subst]; exact e
  · exact CompType.Every.of_subst ((types.and sizes'.to_subst.to_subst).imp fun ht ⟨r, size⟩ => one ht r size)

/-- What the rolled group names, unrolled outside and as it is inside. -/
theorem Group.new_parts (g : Group R C D E sts cs) {f : Option Final} {tus : List TypeUse} {ct : CompType} (m : SubType.SUB f tus ct ∈ rolled C.TYPES.length sts) :
    (∀ tu ∈ tus, Beside C sts cs (tu.toHeapType.subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length)) tu.toHeapType) ∧
      ct.Every fun ht => Beside C sts cs (ht.subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length)) ht := by
  obtain ⟨uses, types⟩ := g.names f tus ct m
  obtain ⟨sizes, sizes'⟩ := named_size m cs
  have one (ht : HeapType) (r : IsRolled C.TYPES.length sts.length ht) (size : ∀ rt k, ht.subst (closing cs) = .DEF rt k → sizeOf rt < sizeOf (closedGroup C.TYPES.length sts cs)) :
      Beside C sts cs (ht.subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length)) ht := by
    rcases r with h | ⟨y, rfl, ly⟩ | ⟨j, rfl, lj⟩
    · rw [abstract_subst h]; exact .abstract_ h
    · rw [show (HeapType.IDX y).subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length) = .IDX y from congrArg TypeUse.toHeapType (unrolling_idx _ _ _)]
      exact .index ly size
    · rw [show (HeapType.REC j).subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length) = .DEF (.REC (rolled C.TYPES.length sts)) j by
        simp only [HeapType.subst, unrolling_rec, lj, ite_true, TypeUse.toHeapType]]
      exact .new lj
  constructor
  · intro tu m'
    refine one _ (uses tu m') fun rt k e => ?_
    have := sizes tu m'
    rw [show tu.subst (closing cs) = .DEF rt k from use_inj (by rw [← TypeUse.toHeapType_subst]; exact e), TypeUse.DEF.sizeOf_spec] at this
    simp only [closedGroup]; omega
  · refine (types.and sizes').imp fun ht ⟨r, size⟩ => one ht r fun rt k e => ?_
    rw [e, HeapType.DEF.sizeOf_spec] at size
    simp only [closedGroup]; omega

/-- Where the one stands for a definition, so does the other one, and what the two name stands beside each other, too. -/
theorem Beside.unroll (g : Group R C D E sts cs) {a b : HeapType} (h : Beside C sts cs a b) {f : Option Final} {tus : List TypeUse} {ct : CompType} (e : Spec.unrollht_ D b = some (.SUB f tus ct)) :
    ∃ tus' ct', Spec.unrollht_ E a = some (.SUB f tus' ct') ∧ shapeOf ct' = shapeOf ct ∧
      ((a = b ∧ tus' = tus ∧ ct' = ct ∧ (∀ tu ∈ tus, Beside C sts cs tu.toHeapType tu.toHeapType) ∧ ct.Every fun ht => Beside C sts cs ht ht) ∨
        (tus' = tus.map (·.subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length)) ∧ ct' = ct.subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length) ∧
          (∀ tu ∈ tus, Beside C sts cs (tu.toHeapType.subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length)) tu.toHeapType) ∧
            ct.Every fun ht => Beside C sts cs (ht.subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length)) ht)) := by
  have new {j : Nat} (l : j < sts.length) (e : D.RECS[j]? = some (.SUB f tus ct)) : Spec.unrolldt ⟨.REC (rolled C.TYPES.length sts), j⟩ =
      some (.SUB f (tus.map (·.subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length))) (ct.subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length))) := by
    rw [unrolldt_map, rolled_length, ← g.recs, e]
    simp only [Option.map_some, SubType.subst, usesSubst_eq]
  cases h with
  | abstract_ h => cases a <;> first | cases e | cases h
  | @index y old small =>
    obtain ⟨d, td, un⟩ := Option.bind_eq_some_iff.mp (show D.TYPES[y.toNat]?.bind Spec.unrolldt = _ from e)
    rw [g.types] at td
    obtain ⟨rt, i⟩ := d
    have size : sizeOf (rt.subst (closing cs)) < sizeOf (closedGroup C.TYPES.length sts cs) := small _ i ((keys g.closed).index y _ td)
    refine ⟨tus, ct, ?_, rfl, .inl ⟨rfl, rfl, rfl, g.old_parts td size un⟩⟩
    show E.TYPES[y.toNat]?.bind Spec.unrolldt = _
    rw [g.at_old old, td]; exact un
  | @definition z rt i at_ small => exact ⟨tus, ct, e, rfl, .inl ⟨rfl, rfl, rfl, g.old_parts at_ small e⟩⟩
  | @newIndex y l l' =>
    have e : D.RECS[y.toNat - C.TYPES.length]? = some (.SUB f tus ct) := e
    have m := List.mem_of_getElem? (g.recs ▸ e)
    refine ⟨_, _, ?_, shapeOf_subst _ _, .inr ⟨rfl, rfl, g.new_parts m⟩⟩
    show E.TYPES[y.toNat]?.bind Spec.unrolldt = _
    have := g.at_new (j := y.toNat - C.TYPES.length) (by omega)
    rw [show C.TYPES.length + (y.toNat - C.TYPES.length) = y.toNat by omega] at this
    rw [this]; exact new (by omega) e
  | @new j l =>
    have e : D.RECS[j]? = some (.SUB f tus ct) := e
    exact ⟨_, _, new l e, shapeOf_subst _ _, .inr ⟨rfl, rfl, g.new_parts (List.mem_of_getElem? (g.recs ▸ e))⟩⟩

/-- Two that are the same outside are the same inside, and the other way round: a definition of the group is none that the group names, for that is smaller when both are closed. -/
theorem Beside.key (g : Group R C D E sts cs) {a b a' b' : HeapType} (h : Beside C sts cs a b) (h' : Beside C sts cs a' b') :
    (keys g.closures).key a = (keys g.closures).key a' ↔ (keys g.closures_inner).key b = (keys g.closures_inner).key b' := by
  show closeAt _ a = closeAt _ a' ↔ closeAt cs b = closeAt cs b'
  -- what each is, closed: outside a definition of the group or the same as inside
  have one {a b : HeapType} (h : Beside C sts cs a b) : (closeAt (closures' C.TYPES.length sts cs) a = closeAt cs b ∧ (∀ j, closeAt cs b ≠ .REC j) ∧
      ∀ rt i, closeAt cs b = .DEF rt i → sizeOf rt < sizeOf (closedGroup C.TYPES.length sts cs)) ∨
      ∃ j, closeAt (closures' C.TYPES.length sts cs) a = .DEF (closedGroup C.TYPES.length sts cs) j ∧ closeAt cs b = .REC j := by
    cases h with
    | abstract_ h =>
      refine .inl ⟨by simp only [closeAt, abstract_subst h], fun j e => ?_, fun rt i e => ?_⟩ <;> simp only [closeAt, abstract_subst h] at e <;> subst e <;> cases h
    | @index y old small =>
      refine .inl ⟨g.close_old old, fun j e => ?_, small⟩
      have e : ((cs[y.toNat]?.map DefType.toTypeUse).getD (.IDX y)).toHeapType = .REC j := e
      cases t : cs[y.toNat]? with
      | none => rw [t] at e; cases e
      | some d => rw [t] at e; cases d; cases e
    | @definition z rt i at_ small =>
      have := names_before g.valid z _ at_ _ _ ⟨fun y l => g.agree.1 y (Nat.lt_trans l (List.getElem?_eq_some_iff.mp at_).1), g.agree.2⟩
      have own : closeAt cs (.DEF rt i) = .DEF (rt.subst (closing cs)) i := rfl
      refine .inl (And.intro ?_ (And.intro (fun j e => ?_) fun rt' k e => ?_))
      · show closeAt _ (DefType.toHeapType ⟨rt, i⟩) = closeAt _ (DefType.toHeapType ⟨rt, i⟩)
        rw [closeAt_def, closeAt_def, this]
      · rw [own] at e; cases e
      · rw [own] at e; cases e; exact small
    | newIndex l l' => exact .inr ⟨_, g.close_new l l', rfl⟩
    | @new j l =>
      refine .inr ⟨j, ?_, rfl⟩
      show HeapType.DEF ((RecType.REC (rolled C.TYPES.length sts)).subst _) j = _
      rw [closedGroup, g.names.agree g.agree]
  rcases one h with ⟨e, n, small⟩ | ⟨j, e, e'⟩ <;> rcases one h' with ⟨f, m, small'⟩ | ⟨k, f, f'⟩
  · rw [e, f]
  · rw [e, f, f']
    exact ⟨fun h => absurd (small _ _ h) (Nat.lt_irrefl _), fun h => absurd h (n k)⟩
  · rw [e, f, e']
    exact ⟨fun h => absurd (small' _ _ h.symm) (Nat.lt_irrefl _), fun h => absurd h.symm (m j)⟩
  · rw [e, f, e', f']
    exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

theorem Beside.known (g : Group (IsLike E) C D E sts cs) {a b : HeapType} (h : Beside C sts cs a b) : Known E a ∧ Known D b := by
  cases h with
  | abstract_ h => exact ⟨.inl h, .inl h⟩
  | @index y old small =>
    obtain ⟨d, td⟩ : ∃ d, C.TYPES[y.toNat]? = some d := ⟨_, List.getElem?_eq_getElem old⟩
    have out : E.TYPES[y.toNat]? = some d := by rw [g.at_old old, td]
    have in_ : D.TYPES[y.toNat]? = some d := by rw [g.types, td]
    exact ⟨.inr (chained_congr (a := d.toHeapType) (shape_index out).symm (fun _ h => by cases h) (g.chained_old td)),
      .inr (chained_congr (a := d.toHeapType) (shape_index in_).symm (fun _ h => by cases h) (g.chained_inner_old in_))⟩
  | @definition z rt i at_ small => exact ⟨.inr (g.chained_old at_), .inr (g.chained_inner_old (y := z) (d := ⟨rt, i⟩) (by rw [g.types]; exact at_))⟩
  | @newIndex y l l' =>
    have at_ := g.at_new (j := y.toNat - C.TYPES.length) (by omega)
    rw [show C.TYPES.length + (y.toNat - C.TYPES.length) = y.toNat by omega] at at_
    obtain ⟨st, e⟩ : ∃ st, D.RECS[y.toNat - C.TYPES.length]? = some st := ⟨_, List.getElem?_eq_getElem (by rw [g.recs, rolled_length]; omega)⟩
    have c : Chained E (DefType.toHeapType ⟨.REC (rolled C.TYPES.length sts), y.toNat - C.TYPES.length⟩) := g.chained_new (by omega)
    exact ⟨.inr (chained_congr (a := DefType.toHeapType ⟨.REC (rolled C.TYPES.length sts), y.toNat - C.TYPES.length⟩) (shape_index at_).symm (fun _ h => by cases h) c), .inr (g.chained_inner.recs _ st e)⟩
  | @new j l =>
    obtain ⟨st, e⟩ : ∃ st, D.RECS[j]? = some st := ⟨_, List.getElem?_eq_getElem (by rw [g.recs, rolled_length]; exact l)⟩
    exact ⟨.inr (g.chained_new l), .inr (g.chained_inner.recs _ st e)⟩

/-- What is an abstract type on the one side is the same one on the other. -/
theorem Beside.abstract_iff {a b : HeapType} (h : Beside C sts cs a b) : (isAbstract a = true ∧ a = b) ∨ (isAbstract a = false ∧ isAbstract b = false) := by
  cases h <;> first | exact .inr ⟨rfl, rfl⟩ | (rename_i h; exact .inl ⟨h, rfl⟩)

theorem Beside.shape (g : Group (IsLike E) C D E sts cs) {a b : HeapType} (h : Beside C sts cs a b) : shape? E a = shape? D b := by
  cases e : Spec.unrollht_ D b with
  | none =>
    rcases h.abstract_iff with ⟨h', rfl⟩ | ⟨_, h'⟩
    · cases a <;> first | rfl | cases h'
    · obtain ⟨un, _⟩ := (h.known g).2.resolve_left (by rw [h']; exact Bool.false_ne_true)
      rw [e] at un; cases un
  | some st =>
    obtain ⟨f, tus, ct⟩ := st
    obtain ⟨tus', ct', e', s, _⟩ := h.unroll g e
    rw [shape_of e, shape_of e', s]

/-- A chain of supertypes outside is one inside. -/
theorem Beside.reaches (g : Group (IsLike E) C D E sts cs) {a a' : HeapType} (r : Reaches (keys g.closures) a a') : ∀ {b b' : HeapType}, Beside C sts cs a b → Beside C sts cs a' b' →
    Reaches (keys g.closures_inner) b b' := by
  induction r with
  | same k => exact fun h h' => .same ((h.key g h').mp k)
  | @step a a' f tus ct tu e m r ih =>
    intro b b' h h'
    obtain ⟨un, _⟩ := known_chained (h.known g).1 e
    cases u : Spec.unrollht_ D b with
    | none => have := h.shape g; rw [shape_of e, shape?, u] at this; cases this
    | some st =>
      obtain ⟨f₀, tus₀, ct₀⟩ := st
      obtain ⟨tus', ct', e', _, parts⟩ := h.unroll g u
      cases e.symm.trans e'
      rcases parts with ⟨_, rfl, rfl, uses, _⟩ | ⟨rfl, rfl, uses, _⟩
      · exact .step u m (ih (uses tu m) h')
      · obtain ⟨tu₀, m₀, rfl⟩ := List.mem_map.mp m
        exact .step u m₀ (ih (by rw [← TypeUse.toHeapType_subst]; exact uses tu₀ m₀) h')

/-- spec 016 FR9: of two heap types that a group names, the one is below the other inside of the group if it is outside. -/
theorem Beside.below (g : Group (IsLike E) C D E sts cs) {a a' b b' : HeapType} (h : Beside C sts cs a b) (h' : Beside C sts cs a' b') (k : Below (keys g.closures) a a') : Below (keys g.closures_inner) b b' := by
  -- an abstract type is the same on both sides
  have same {a b : HeapType} (h : Beside C sts cs a b) (n : isAbstract a = true) : b = a := by rcases h.abstract_iff with ⟨_, e⟩ | ⟨e, _⟩; exact e.symm; rw [n] at e; cases e
  cases k with
  | bot => rw [same h rfl]; exact .bot
  | abstract_ k => rw [same h (abstract_left k), same h' (abstract_right k)]; exact .abstract_ k
  | up e k => rw [same h' (abstract_right k)]; exact .up (h.shape g ▸ e) k
  | down e k =>
    rename_i s
    have n : isAbstract a = true := by subst k; cases s <;> rfl
    rw [same h n]; exact .down (h'.shape g ▸ e) k
  | reaches e e' r => exact .reaches (h.shape g ▸ e) (h'.shape g ▸ e') (Beside.reaches g r h h')

/-! ### The group is valid -/

/-- What a written definition names, outside and rolled. -/
theorem IsWritten.beside {ht : HeapType} (w : IsWritten (C.TYPES.length + sts.length) ht)
    (small : ∀ rt i, (ht.subst (rolling C.TYPES.length sts.length)).subst (closing cs) = .DEF rt i → sizeOf rt < sizeOf (closedGroup C.TYPES.length sts cs)) :
    Beside C sts cs ht (ht.subst (rolling C.TYPES.length sts.length)) := by
  rcases w with h | ⟨y, rfl, l⟩
  · rw [abstract_subst h]; exact .abstract_ h
  · by_cases old : y.toNat < C.TYPES.length
    · have same : (HeapType.IDX y).subst (rolling C.TYPES.length sts.length) = .IDX y := congrArg TypeUse.toHeapType (roll_old old)
      rw [same] at small ⊢
      exact .index old small
    · have same : (HeapType.IDX y).subst (rolling C.TYPES.length sts.length) = .REC (y.toNat - C.TYPES.length) := congrArg TypeUse.toHeapType (roll_new (by omega) l)
      rw [same]
      exact .newIndex (by omega) l

/-- A rolled heap type that stands beside one outside is valid inside. -/
theorem Beside.ok (g : Group R C D E sts cs) {a b : HeapType} (h : Beside C sts cs a b) (n : ∀ rt i, b ≠ .DEF rt i) : Spec.Heaptype_ok D b := by
  cases h with
  | abstract_ h => exact abstract_ok h
  | @index y old _ => exact .typeuse (typeuse := .IDX y) (.typeidx (dt := C.TYPES[y.toNat]) (by rw [g.types, List.getElem?_eq_getElem old]))
  | @definition _ rt i => exact absurd rfl (n rt i)
  | @newIndex y l l' =>
    have : y.toNat - C.TYPES.length < D.RECS.length := by rw [g.recs, rolled_length]; omega
    exact .typeuse (typeuse := .REC _) (.rec_ (List.getElem?_eq_getElem this))
  | @new j l => exact .typeuse (typeuse := .REC _) (.rec_ (List.getElem?_eq_getElem (by rw [g.recs, rolled_length]; exact l)))

theorem rolled_defined {x n : Nat} {ht : HeapType} (w : IsWritten (x + n) ht) (rt : RecType) (i : Nat) : ht.subst (rolling x n) ≠ .DEF rt i := by
  rcases w.rolled with h | ⟨y, h, _⟩ | ⟨j, h, _⟩ <;> intro e <;> rw [e] at h <;> cases h

theorem Group.chained_all (g : Group (IsLike E) C D E sts cs) : ChainedContext E := ⟨g.chained_outer, fun i st e => by simp [g.alone'] at e⟩

/-- The supertypes of a rolled group are valid in it, and stand before. -/
theorem Group.goodRecs (g : Group (IsLike E) C D E sts cs) : GoodRecs D := by
  constructor <;> intro i f tus ct e tu m
  · rcases (g.names f tus ct (List.mem_of_getElem? (g.recs ▸ e))).1 tu m with h | ⟨y, h, l⟩ | ⟨j, h, l⟩
    · cases tu <;> cases h
    · obtain rfl : tu = .IDX y := use_inj h
      exact .typeidx (dt := C.TYPES[y.toNat]) (by rw [g.types, List.getElem?_eq_getElem l])
    · obtain rfl : tu = .REC j := use_inj h
      exact .rec_ (List.getElem?_eq_getElem (by rw [g.recs, rolled_length]; exact l))
  · exact ((g.good i _ e).2 tu m).1

/-- spec 016 FR9: each definition of a group that was checked as it is written is valid in the rolled group. -/
theorem Group.subtype_ok (g : Group (IsUnder E) C D E sts cs) (j : Nat) (st : SubType) (e : D.RECS[j]? = some st) : Spec.Subtype_ok2 D st (.OK j) := by
  obtain ⟨l, f, xs, ct, rfl, c, w⟩ := g.rolled_at e
  have m := List.mem_of_getElem? (g.recs ▸ e)
  obtain ⟨one, all⟩ := g.like.good j _ e
  obtain ⟨_, sizes⟩ := named_size m cs
  have own : ct.Every fun ht => Beside C sts cs ht (ht.subst (rolling C.TYPES.length sts.length)) :=
    (w.and sizes.to_subst).imp fun ht ⟨w, size⟩ => w.beside fun rt i e => by rw [e, HeapType.DEF.sizeOf_spec] at size; simp only [closedGroup]; omega
  have chained := g.like.chained_inner
  have outer : ∀ ht, Beside C sts cs ht (ht.subst (rolling C.TYPES.length sts.length)) → Known E ht := fun ht b => (b.known g.like).1
  -- the definition itself
  have ok : Spec.Comptype_ok D (ct.subst (rolling C.TYPES.length sts.length)) :=
    comptype_of_every (CompType.Every.of_subst ((own.and w).imp fun ht ⟨b, w⟩ => b.ok g (rolled_defined w)))
  rcases xs with _ | ⟨z, _ | ⟨_, _⟩⟩
  · exact .mk (comptype's := []) (typeuse'ss := []) (by simp) (by simp) (by simp) rfl rfl (by simp) ok (by simp)
  · obtain ⟨before, d, us, ct', td, un, sub⟩ := c.supers z (by simp)
    obtain ⟨_, us₀, ct₀, un₀, _⟩ := all _ (List.mem_map_of_mem (f := fun z => (TypeUse.IDX z).subst (rolling C.TYPES.length sts.length)) (by simp : z ∈ [z]))
    refine .mk (comptype's := [ct₀]) (typeuse'ss := [us₀]) (by simp) (fun tu mt => ?_) (fun tu mt => (all tu mt).1) rfl rfl (fun a b c' mz => ?_) ok fun a ma => ?_
    · obtain rfl : tu = _ := by simpa using mt
      have w' : IsWritten (C.TYPES.length + sts.length) (.IDX z) := .inr ⟨z, rfl, by omega⟩
      have b : Spec.Heaptype_ok D ((HeapType.IDX z).subst (rolling C.TYPES.length sts.length)) := by
        refine (w'.beside fun rt i e => ?_).ok g (rolled_defined w')
        have := (named_size m cs).1 _ (List.mem_map_of_mem (f := fun z => (TypeUse.IDX z).subst (rolling C.TYPES.length sts.length)) (by simp : z ∈ [z]))
        have same : ((TypeUse.IDX z).subst (rolling C.TYPES.length sts.length)).subst (closing cs) = .DEF rt i := use_inj (by rw [← TypeUse.toHeapType_subst]; exact e)
        rw [same, TypeUse.DEF.sizeOf_spec] at this
        simp only [closedGroup]; omega
      exact use_of_heap (tu := (TypeUse.IDX z).subst (rolling C.TYPES.length sts.length)) b
    · simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at mz
      obtain ⟨rfl, rfl, rfl⟩ := mz
      exact un₀
    · obtain rfl : a = ct₀ := by simpa using ma
      -- outside the definition is below its supertype, so inside it is, too: what both name stands beside each other
      have carries {P Q : HeapType → Prop} {σ τ σ' τ' : Subst} (hp : ∀ p, P p → Beside C sts cs (p.subst σ) (p.subst σ')) (hq : ∀ q, Q q → Beside C sts cs (q.subst τ) (q.subst τ')) :
          Carries E D P Q σ τ σ' τ' := fun p q hp' hq' s =>
        have b := hp p hp'
        have b' := hq q hq'
        sub_of_below chained g.like.goodRecs (b.below g.like b' (below_of_sub s _ g.like.chained_all (b.known g.like).1 (b'.known g.like).1)) (b.known g.like).2 (b'.known g.like).2
      have wz : IsWritten (C.TYPES.length + sts.length) (.IDX z) := .inr ⟨z, rfl, by omega⟩
      have bz : Beside C sts cs (.IDX z) ((HeapType.IDX z).subst (rolling C.TYPES.length sts.length)) := wz.beside fun rt i e => by
        have := (named_size m cs).1 _ (List.mem_map_of_mem (f := fun z => (TypeUse.IDX z).subst (rolling C.TYPES.length sts.length)) (by simp : z ∈ [z]))
        have same : ((TypeUse.IDX z).subst (rolling C.TYPES.length sts.length)).subst (closing cs) = .DEF rt i := use_inj (by rw [← TypeUse.toHeapType_subst]; exact e)
        rw [same, TypeUse.DEF.sizeOf_spec] at this
        simp only [closedGroup]; omega
      obtain ⟨tus', ct₁, un₁, _, parts⟩ := bz.unroll g (show Spec.unrollht_ D _ = _ from un₀)
      have un' : Spec.unrollht_ E (.IDX z) = some (.SUB none us ct') := by rw [shape_index td]; exact un
      cases un₁.symm.trans un'
      have left : ∀ p, (fun ht => Beside C sts cs ht (ht.subst (rolling C.TYPES.length sts.length))) p → Beside C sts cs (p.subst TypeVar.toTypeUse) (p.subst (rolling C.TYPES.length sts.length)) :=
        fun p h => by rw [HeapType.subst_id]; exact h
      have sub : Spec.Comptype_sub E (ct.subst TypeVar.toTypeUse) ct' := by rw [CompType.subst_id]; exact sub
      rcases parts with ⟨_, _, rfl, _, types⟩ | ⟨_, rfl, _, types⟩
      · have right : ∀ q, (fun ht => Beside C sts cs ht ht) q → Beside C sts cs (q.subst TypeVar.toTypeUse) (q.subst TypeVar.toTypeUse) := fun q h => by rw [HeapType.subst_id]; exact h
        have := comp_carry (carries left right) (carries right left) own types (by rw [CompType.subst_id ct']; exact sub)
        rwa [CompType.subst_id] at this
      · have right : ∀ q, (fun ht => Beside C sts cs (ht.subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length)) ht) q →
            Beside C sts cs (q.subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length)) (q.subst TypeVar.toTypeUse) := fun q h => by rw [HeapType.subst_id]; exact h
        have := comp_carry (carries left right) (carries right left) own types sub
        rwa [CompType.subst_id] at this
  · have := c.one; simp at this

/-- A definition of the group as the group is written, and as it stands for itself: rolled and unrolled. -/
theorem Group.unrolled (g : Group R C D E sts cs) {j : Nat} (l : j < sts.length) : ∃ f xs ct, sts[j]? = some (.SUB f (xs.map .IDX) ct) ∧ Checked R E (C.TYPES.length + j) xs ct ∧ ct.Every (IsWritten (C.TYPES.length + sts.length)) ∧
    Spec.unrolldt ⟨.REC (rolled C.TYPES.length sts), j⟩ = some (.SUB f (xs.map fun z => ((TypeUse.IDX z).subst (rolling C.TYPES.length sts.length)).subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length))
      ((ct.subst (rolling C.TYPES.length sts.length)).subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length))) := by
  have e : sts[j]? = some sts[j] := List.getElem?_eq_getElem l
  obtain ⟨f, xs, ct, e', c, w⟩ := g.ok j _ e
  refine ⟨f, xs, ct, e' ▸ e, c, w, ?_⟩
  rw [unrolldt_map, rolled_length, rolled, List.getElem?_map, e, e']
  simp only [Option.map_some, SubType.subst, usesSubst_eq, List.map_map]
  rfl

/-- Closed, a written type of the group is the same whether it is rolled and unrolled before or not. -/
theorem Group.close_rolled (g : Group R C D E sts cs) {ht : HeapType} (w : IsWritten (C.TYPES.length + sts.length) ht) :
    ((ht.subst (rolling C.TYPES.length sts.length)).subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length)).subst (closing (closures' C.TYPES.length sts cs)) = ht.subst (closing (closures' C.TYPES.length sts cs)) := by
  rcases w with a | ⟨y, rfl, l⟩
  · rw [abstract_subst a, abstract_subst a]
  · by_cases old : y.toNat < C.TYPES.length
    · rw [show (HeapType.IDX y).subst (rolling C.TYPES.length sts.length) = .IDX y from congrArg TypeUse.toHeapType (roll_old old),
        show (HeapType.IDX y).subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length) = .IDX y from congrArg TypeUse.toHeapType (unrolling_idx _ _ _)]
    · have new := g.close_new (y := y) (by omega) l
      rw [show (HeapType.IDX y).subst (rolling C.TYPES.length sts.length) = .REC (y.toNat - C.TYPES.length) from congrArg TypeUse.toHeapType (roll_new (by omega) l),
        show (HeapType.REC (y.toNat - C.TYPES.length)).subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length) = .DEF (.REC (rolled C.TYPES.length sts)) (y.toNat - C.TYPES.length) by
          simp only [HeapType.subst, unrolling_rec, show y.toNat - C.TYPES.length < sts.length by omega, ite_true, TypeUse.toHeapType]]
      refine Eq.trans ?_ new.symm
      simp only [HeapType.subst, closedGroup, g.names.agree g.agree]

/-- More of each definition and its supertype. -/
theorem Group.strengthen {R' : Idx → CompType → Prop} (g : Group R C D E sts cs) (h : ∀ (j : Nat) (f : Option Final) (xs : List Idx) (ct : CompType), sts[j]? = some (.SUB f (xs.map .IDX) ct) → ∀ z ∈ xs, R' z ct) : Group R' C D E sts cs :=
  { g with ok := fun j st e => have ⟨f, xs, ct, e', c, w⟩ := g.ok j st e; ⟨f, xs, ct, e', ⟨c.one, c.ok, fun z m => ⟨(c.supers z m).1, h j f xs ct (e' ▸ e) z m⟩⟩, w⟩ }

theorem Group.new_index (g : Group R C D E sts cs) {x : Nat} {d : DefType} (e : E.TYPES[x]? = some d) (l : ¬x < C.TYPES.length) : ∃ k, x = C.TYPES.length + k ∧ k < sts.length ∧ d = ⟨.REC (rolled C.TYPES.length sts), k⟩ := by
  have l' : x - C.TYPES.length < sts.length := by
    have := (List.getElem?_eq_some_iff.mp e).1
    rw [g.all, List.length_append] at this; simp [defined] at this; omega
  have : x = C.TYPES.length + (x - C.TYPES.length) := by omega
  rw [this, g.at_new l'] at e
  exact ⟨_, this, l', (Option.some.inj e).symm⟩

/-- No chain of a group that is being checked is too long: each supertype stands before its type. -/
theorem Group.short (g : Group R C D E sts cs) (x : Nat) : ∀ d, E.TYPES[x]? = some d → EndsWithin E x d.toHeapType := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro d e
    by_cases l : x < C.TYPES.length
    · have e' : C.TYPES[x]? = some d := g.at_old l ▸ e
      exact (short_chains g.valid g.own x d e').more g.extends_ (.inr ((chainedContext g.valid).types x d e'))
    · obtain ⟨k, rfl, l', rfl⟩ := g.new_index e l
      obtain ⟨f, xs, ct, _, c, w, un⟩ := g.unrolled l'
      have before : ∀ f' tus ct', Spec.unrollht_ E (DefType.toHeapType ⟨.REC (rolled C.TYPES.length sts), k⟩) = some (.SUB f' tus ct') → ∀ tu ∈ tus, ∃ y < C.TYPES.length + k, EndsWithin E y tu.toHeapType := by
        intro f' tus ct' u tu m
        cases un.symm.trans u
        obtain ⟨z, mz, rfl⟩ := List.mem_map.mp m
        have lz := (c.supers z mz).1
        refine ⟨z.toNat, lz, ?_⟩
        by_cases old : z.toNat < C.TYPES.length
        · rw [roll_old old, show (TypeUse.IDX z).subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length) = .IDX z from unrolling_idx _ _ _]
          have here : E.TYPES[z.toNat]? = some C.TYPES[z.toNat] := by rw [g.at_old old]; exact List.getElem?_eq_getElem old
          have same : Spec.unrollht_ E (DefType.toHeapType C.TYPES[z.toNat]) = Spec.unrollht_ E (TypeUse.IDX z).toHeapType := (shape_index here).symm
          exact (ih _ lz _ here).congr same
        · rw [roll_new (by omega) (by omega), show (TypeUse.REC (z.toNat - C.TYPES.length)).subst (unrolling (.REC (rolled C.TYPES.length sts)) sts.length) = .DEF (.REC (rolled C.TYPES.length sts)) (z.toNat - C.TYPES.length) by
            simp only [TypeUse.subst, unrolling_rec, show z.toNat - C.TYPES.length < sts.length by omega, ite_true]]
          exact ih _ lz _ (by rw [show z.toNat = C.TYPES.length + (z.toNat - C.TYPES.length) by omega]; exact g.at_new (by omega))
      generalize C.TYPES.length + k = x at ih before
      cases x with
      | zero => intro f tus ct u; exact List.eq_nil_iff_forall_not_mem.mpr fun tu m => by obtain ⟨y, l, _⟩ := before f tus ct u tu m; omega
      | succ x => intro f tus ct u tu m; obtain ⟨y, l, h⟩ := before f tus ct u tu m; exact h.mono (by omega)

/-- So matching can be asked about the types of a group as soon as each is like its supertype. -/
theorem Group.comparable (g : Group (IsLike E) C D E sts cs) : Comparable E := ⟨g.chained_all, ⟨fun i f tus ct e => by simp [g.alone'] at e, fun i f tus ct e => by simp [g.alone'] at e⟩⟩

theorem Group.fit (g : Group (IsLike E) C D E sts cs) (y : Nat) (d : DefType) (e : E.TYPES[y]? = some d) : Fit E d.toHeapType := by
  have size : y ≤ longest := by
    have small := g.closures.small
    rw [g.closures.each, List.length_map] at small
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp e).1 small)
  have apart : ∀ i, d.toHeapType ≠ .REC i := fun i h => by cases d; cases h
  exact ⟨.inr (g.chained_all.types y d e), apart, y, size, g.short y d e⟩

/-- What the unrolled definition of a type names: abstract types, and types of the context by their indices or as themselves. -/
theorem unrolled_names {E : Context} (own : AsInAModule E) {z : Nat} {d : DefType} (e : E.TYPES[z]? = some d) {f : Option Final} {us : List TypeUse} {ct : CompType} (un : Spec.unrolldt d = some (.SUB f us ct)) {P : HeapType → Prop}
    (abs : ∀ ht, isAbstract ht = true → P ht) (index : ∀ (y : TypeIdx) d, E.TYPES[y.toNat]? = some d → P (.IDX y)) (itself : ∀ (y : Nat) d, E.TYPES[y]? = some d → P d.toHeapType) : ct.Every P := by
  obtain ⟨x, sts, i, rfl, here, l, group, names⟩ := own z d e
  rw [unrolldt_map] at un
  obtain ⟨⟨f₀, us₀, ct₀⟩, get, e₀⟩ := Option.map_eq_some_iff.mp un
  simp only [SubType.subst, SubType.SUB.injEq] at e₀
  obtain ⟨_, _, rfl⟩ := e₀
  have bound := (List.getElem?_eq_some_iff.mp e).1
  refine CompType.Every.of_subst ((names _ _ _ (List.mem_of_getElem? get)).2.imp fun ht r => ?_)
  rcases r with a | ⟨y, rfl, ly⟩ | ⟨j, rfl, lj⟩
  · rw [abstract_subst a]; exact abs ht a
  · rw [show (HeapType.IDX y).subst (unrolling (.REC sts) sts.length) = .IDX y from congrArg TypeUse.toHeapType (unrolling_idx _ _ _)]
    exact index y _ (List.getElem?_eq_getElem (by omega))
  · rw [show (HeapType.REC j).subst (unrolling (.REC sts) sts.length) = .DEF (.REC sts) j by simp only [HeapType.subst, unrolling_rec, lj, ite_true, TypeUse.toHeapType]]
    exact itself _ _ (group j lj)

/-- The defined types that a group gives are valid beside the types before it. -/
theorem Group.defined_ok (g : Group (IsUnder E) C D E sts cs) {C' : Context} (t : C'.TYPES = C.TYPES) (r : C'.RECS = []) {j : Nat} (l : j < sts.length) : Spec.Deftype_ok C' ⟨.REC (rolled C.TYPES.length sts), j⟩ := by
  refine .mk (n := (rolled C.TYPES.length sts).length) rfl (group_of_all _ 0 fun k st e => ?_) rfl (by rw [rolled_length]; exact l)
  rw [Nat.zero_add]
  exact subtype_ok_congr (g.subtype_ok k st (by rw [g.recs]; exact e)) _ ⟨t.trans g.types.symm, by rw [g.recs]; simp [r]⟩

/-- spec 016 FR9: the types with a checked group behind them are valid again. -/
theorem Group.valid_all (g : Group (IsUnder E) C D E sts cs) : ValidTypes E where
  types := fun i d e => by
    by_cases l : i < C.TYPES.length
    · obtain ⟨C', m, le, t, r, ok⟩ := g.valid.types i d (g.at_old l ▸ e)
      exact ⟨C', m, le, by rw [t, g.all, List.take_append_of_le_length (by omega)], r, ok⟩
    · obtain ⟨k, rfl⟩ : ∃ k, i = C.TYPES.length + k := ⟨i - C.TYPES.length, by omega⟩
      have l' : k < sts.length := by
        have := (List.getElem?_eq_some_iff.mp e).1
        rw [g.all, List.length_append] at this; simp [defined] at this; omega
      rw [g.at_new l'] at e
      cases e
      exact ⟨{ C with RECS := [] }, C.TYPES.length, by omega, by simp [g.all], rfl, g.defined_ok (C' := { C with RECS := [] }) rfl rfl l'⟩
  recs := ⟨E, ⟨rfl, rfl⟩, fun i st e => by simp [g.alone'] at e⟩

/-- And they stand as those of a module do. -/
theorem Group.own_all (g : Group R C D E sts cs) : AsInAModule E := by
  intro y d e
  by_cases l : y < C.TYPES.length
  · obtain ⟨x, own, i, rfl, here, li, each, names⟩ := g.own y d (g.at_old l ▸ e)
    refine ⟨x, own, i, rfl, here, li, fun j lj => ?_, names⟩
    rw [g.at_old (List.getElem?_eq_some_iff.mp (each j lj)).1]; exact each j lj
  · obtain ⟨k, rfl⟩ : ∃ k, y = C.TYPES.length + k := ⟨y - C.TYPES.length, by omega⟩
    have l' : k < sts.length := by
      have := (List.getElem?_eq_some_iff.mp e).1
      rw [g.all, List.length_append] at this; simp [defined] at this; omega
    rw [g.at_new l'] at e
    cases e
    have size := rolled_length C.TYPES.length sts
    exact ⟨C.TYPES.length, rolled C.TYPES.length sts, k, rfl, rfl, by omega, fun j lj => g.at_new (by omega), fun f tus ct m => by rw [size]; exact g.names f tus ct m⟩

end

/-! ## The types of a module -/

/-- What holds of the types of a module while they are checked, group by group. -/
structure Typed (C : Context) (cs : List DefType) : Prop where
  valid : ValidTypes C
  own : AsInAModule C
  closed : Closures C cs
  alone : C.RECS = []

theorem typed_empty {C : Context} (t : C.TYPES = []) (r : C.RECS = []) : Typed C [] where
  valid := ⟨fun i d e => by simp [t] at e, C, ⟨rfl, rfl⟩, fun i st e => by simp [r] at e⟩
  own := fun y d e => by simp [t] at e
  closed := ⟨by simp, by rw [t]; rfl, by rw [t]; rfl⟩
  alone := r

/-- What a heap type of a module can be as it is written: it is abstract, or an index. The other two are for the semantics alone (`typeuse/sem` of the source), and neither the binary format nor the text has them. -/
def SyntaxOnly (ht : HeapType) : Prop := isAbstract ht = true ∨ ∃ y : TypeIdx, ht = .IDX y

/-- What the rules accept as a group is one, and has less than 2^32 types with those before it: an index has to be there behind the last one, too. -/
theorem group_of_ok {C : Context} {cs : List DefType} (h : Typed C cs) {sts : List SubType} {dts : List DefType} (ok : Spec.Type_ok C (.TYPE (.REC sts)) dts)
    (written : ∀ f tus ct, SubType.SUB f tus ct ∈ sts → ct.Every SyntaxOnly) :
    dts = defined C.TYPES.length sts ∧ C.TYPES.length + sts.length < 2 ^ 32 ∧
      ∀ E : Context, E.TYPES = C.TYPES ++ dts → E.RECS = [] → Group (IsUnder E) C { C with RECS := rolled C.TYPES.length sts } E sts cs := by
  cases ok with
  | @mk _ _ x at_ roll ok =>
    have small : C.TYPES.length + sts.length < 2 ^ 32 := by rw [← at_]; exact group_ends ok
    rw [rolldt_eq, at_, ite_eq_left (.inr (Nat.le_of_lt small))] at roll
    obtain rfl : dts = defined C.TYPES.length sts := (Option.some.inj roll).symm
    refine ⟨rfl, small, fun E t r => ⟨h.valid, h.own, h.closed, Nat.le_of_lt small, rfl, rfl, t, h.alone, r, fun j st e => ?_⟩⟩
    obtain ⟨y, l, ok⟩ := group_types ok j st e
    obtain ⟨f, xs, ct, rfl, c⟩ := checked ok
    have c : Checked (IsUnder E) E (C.TYPES.length + j) xs ct := by
      rw [l, at_] at c
      have same : SameTypes E { C with TYPES := C.TYPES ++ defined C.TYPES.length sts } := ⟨t, by rw [r]; exact h.alone.symm⟩
      exact ⟨c.one, comptype_ok_congr c.ok _ same, fun z m => have ⟨b, d, us, ct', td, un, s⟩ := c.supers z m; ⟨b, d, us, ct', by rw [same.1]; exact td, un, comptype_sub_congr s _ same⟩⟩
    refine ⟨f, xs, ct, rfl, c, ((comptype_every c.ok).and (written _ _ _ (List.mem_of_getElem? e))).imp fun ht ⟨ok, w⟩ => ?_⟩
    rcases w with w | ⟨y, rfl⟩
    · exact .inl w
    · refine .inr ⟨y, rfl, ?_⟩
      have : Spec.Typeuse_ok E (.IDX y) := use_of_heap (tu := .IDX y) ok
      cases this with
      | typeidx e => have := (List.getElem?_eq_some_iff.mp e).1; rw [t] at this; simpa [defined] using this

/-- spec 016 FR9: with a group that the rules accept behind them, the types of a module are such again. -/
theorem typed_group {C : Context} {cs : List DefType} (h : Typed C cs) {sts : List SubType} {dts : List DefType} (ok : Spec.Type_ok C (.TYPE (.REC sts)) dts)
    (written : ∀ f tus ct, SubType.SUB f tus ct ∈ sts → ct.Every SyntaxOnly) :
    dts = defined C.TYPES.length sts ∧ C.TYPES.length + sts.length ≤ 2 ^ 32 ∧ ∀ E : Context, E.TYPES = C.TYPES ++ dts → E.RECS = [] → Typed E (closures' C.TYPES.length sts cs) := by
  obtain ⟨e, small, group⟩ := group_of_ok h ok written
  exact ⟨e, Nat.le_of_lt small, fun E t r => have g := group E t r; ⟨g.valid_all, g.own_all, g.closures, r⟩⟩

/-! ## What runs makes the same closures -/

theorem subst_all_eq {cs : List DefType} (h : cs.length ≤ 2 ^ 32) : (ds : List DefType) → Spec.subst_all_deftypes ds (cs.map DefType.toTypeUse) = some (ds.map (·.subst (closing cs)))
  | [] => rfl
  | d :: ds => by simp only [Spec.subst_all_deftypes, subst_all_deftype_eq d h, subst_all_eq h ds, Option.bind_eq_bind, Option.bind_some, List.map_cons, List.singleton_append]

/-- spec 016 FR9: `addType`, which whoever checks or runs a module calls for each group, gives the closures of the types with that group. -/
theorem addType_spec {cs : List DefType} {sts : List SubType} (small : cs.length + sts.length ≤ 2 ^ 32) : addType cs.toArray (.REC sts) = some (closures' cs.length sts cs).toArray := by
  have roll : Spec.rolldt (BitVec.ofNat 32 cs.length) (.REC sts) = some (defined cs.length sts) := by
    rcases sts with _ | ⟨st, sts⟩
    · rfl
    · have l : cs.length < 2 ^ 32 := by simp only [List.length_cons] at small; omega
      have same : (BitVec.ofNat 32 cs.length).toNat = cs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l]
      rw [rolldt_eq, same, ite_eq_left (.inr small)]; rfl
  have all := subst_all_eq (cs := cs) (by omega) (defined cs.length sts)
  simp only [addType, List.size_toArray, roll, Option.bind_eq_bind, Option.bind_some, all]
  simp [closures']

/-- The groups of a module, one after the other. -/
def addAll (ts : Array DefType) (types : List TypeDef) : Option (Array DefType) := types.foldlM (fun ts (.TYPE rt) => addType ts rt) ts

/-- What is written in the type section of a module: no recursive index and no defined type. -/
def TypesAsWritten (types : List TypeDef) : Prop := ∀ sts, TypeDef.TYPE (.REC sts) ∈ types → ∀ f tus ct, SubType.SUB f tus ct ∈ sts → ct.Every SyntaxOnly

theorem typed_types : (types : List TypeDef) → {C : Context} → {cs dts : List DefType} → Typed C cs → Spec.Types_ok C types dts → TypesAsWritten types →
    ∃ cs', Typed { C with TYPES := C.TYPES ++ dts } cs' ∧ addAll cs.toArray types = some cs'.toArray
  | [], C, cs, dts, h, ok, _ => by
    cases ok
    refine ⟨cs, ?_, rfl⟩
    have : { C with TYPES := C.TYPES ++ [] } = C := by simp
    rw [this]; exact h
  | .TYPE (.REC sts) :: types, C, cs, dts, h, ok, w => by
    generalize e : TypeDef.TYPE (.REC sts) :: types = all at ok
    cases ok with
    | empty => cases e
    | @cons _ _ _ dts₁ dts₂ one rest =>
      cases e
      obtain ⟨rfl, small, group⟩ := typed_group h one fun f tus ct m => w sts (by simp) f tus ct m
      have len : cs.length = C.TYPES.length := by rw [h.closed.each]; simp
      obtain ⟨cs', typed, same⟩ := typed_types _ (group { C with TYPES := C.TYPES ++ defined C.TYPES.length sts } rfl h.alone) rest fun sts m => w sts (by simp [m])
      refine ⟨cs', by simpa [List.append_assoc] using typed, ?_⟩
      show ((addType cs.toArray (.REC sts)).bind fun ts => addAll ts _) = _
      rw [addType_spec (len ▸ small), Option.bind_some, len]; exact same

/-- An index is what matching can be asked about, if the type that it stands for is. -/
theorem fit_index {C : Context} {x : TypeIdx} {d : DefType} (e : C.TYPES[x.toNat]? = some d) (h : Fit C d.toHeapType) : Fit C (.IDX x) := by
  have same : Spec.unrollht_ C d.toHeapType = Spec.unrollht_ C (.IDX x) := (shape_index e).symm
  obtain ⟨n, l, short⟩ := h.short
  have c : Chained C d.toHeapType := by rcases h.known with a | c; cases d; cases a; exact c
  have apart : ∀ i, HeapType.IDX x ≠ .REC i := fun i h => by cases h
  exact ⟨.inr (chained_congr same h.apart c), apart, n, l, short.congr same⟩

/-- A valid heap type that is written is what matching can be asked about, if the types of the context are. -/
theorem fit_written {C : Context} (all : ∀ (y : Nat) (d : DefType), C.TYPES[y]? = some d → Fit C d.toHeapType) {ht : HeapType} (w : SyntaxOnly ht) (ok : Spec.Heaptype_ok C ht) : Fit C ht := by
  rcases w with a | ⟨y, rfl⟩
  · have apart : ∀ i, ht ≠ .REC i := fun i h => by rw [h] at a; cases a
    refine ⟨.inl a, apart, 0, Nat.zero_le _, fun f tus ct u => ?_⟩
    cases ht <;> first | cases u | cases a
  · have : Spec.Typeuse_ok C (.IDX y) := use_of_heap (tu := .IDX y) ok
    cases this with
    | typeidx e => exact fit_index e (all _ _ e)

/-- spec 016 FR9: **the types of a module.** If a module is valid, its types make a context that the theorems on matching are about: they are valid, matching can be asked about each that is written, and the array that `addType`
makes of them, one group after the other, is that of their closures. `TypesAsWritten` is what no module that is read breaks: the two forms of type uses that only the semantics has stand in none. -/
theorem module_types {m : Module} {mt : ModuleType} (ok : Spec.Module_ok m mt) (w : TypesAsWritten m.types) :
    ∃ (dts : List DefType) (cs : List DefType), Spec.Types_ok noContext m.types dts ∧ addAll #[] m.types = some cs.toArray ∧
      ∀ C : Context, C.TYPES = dts → C.RECS = [] → ValidTypes C ∧ Closures C cs ∧ ∀ ht, SyntaxOnly ht → Spec.Heaptype_ok C ht → Fit C ht := by
  cases ok with
  | @mk types _ _ _ _ _ _ _ _ _ _ _ _ _ dts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ types_ok =>
    obtain ⟨cs, typed, run⟩ := typed_types types (typed_empty (C := noContext) rfl rfl) types_ok w
    refine ⟨dts, cs, types_ok, run, fun C t r => ?_⟩
    have same : SameTypes C { noContext with TYPES := noContext.TYPES ++ dts } := ⟨by rw [t]; simp [noContext], by rw [r]; rfl⟩
    have valid : ValidTypes C := ⟨fun i d e => typed.valid.types i d (same.1 ▸ e) |>.imp fun C' => .imp fun m ⟨le, t, rest⟩ => ⟨le, by rw [t, same.1], rest⟩,
      C, ⟨rfl, rfl⟩, fun i st e => by simp [r] at e⟩
    have own : AsInAModule C := by intro y d e; rw [same.1] at e ⊢; exact typed.own y d e
    have closed : Closures C cs := ⟨typed.closed.small, by rw [same.1]; exact typed.closed.clos, by rw [same.1]; exact typed.closed.each⟩
    refine ⟨valid, closed, fun ht => fit_written fun y d at_ => ?_⟩
    have size : y ≤ longest := by
      have small := closed.small
      rw [closed.each, List.length_map] at small
      exact Nat.le_of_lt (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 small)
    have apart : ∀ i, d.toHeapType ≠ .REC i := fun i h => by cases d; cases h
    exact ⟨.inr ((chainedContext valid).types y d at_), apart, y, size, short_chains valid own y d at_⟩

end Wasm.Types
