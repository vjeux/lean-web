import Wasm.Gen.SoundnessContexts
import Wasm.Unrolled

/-!
# Chains of supertypes

Of a definition the rules for heap types only ask for two things: whether it is a structure, an array or a function, and what its supertypes are. In a valid context the supertypes of a valid type make a
chain that ends, of types that are all alike in the first (spec 016 FR9).
-/

namespace Wasm.Types

/-- What the rules for heap types ask of a composite type. -/
inductive Shape where
  | struct | array | func
deriving DecidableEq, Repr

def shapeOf : CompType → Shape
  | .STRUCT _ => .struct
  | .ARRAY _ => .array
  | .FUNC _ _ => .func

theorem shape_of_subst {ct ct' : CompType} {tvs : List TypeVar} {tus : List TypeUse} (h : Spec.subst_comptype ct tvs tus = some ct') : shapeOf ct' = shapeOf ct := by
  cases ct <;> simp only [Spec.subst_comptype, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  · obtain ⟨_, _, rfl⟩ := h; rfl
  · obtain ⟨_, _, rfl⟩ := h; rfl
  · obtain ⟨_, _, _, _, rfl⟩ := h; rfl

theorem shape_of_sub {C : Context} {ct ct' : CompType} (h : Spec.Comptype_sub C ct ct') : shapeOf ct = shapeOf ct' := by cases h <;> rfl

/-- A concrete heap type whose supertypes make a chain that ends. Each has one at most, of its own shape, and only a recursive index has recursive indices above it. -/
inductive Chained (C : Context) : HeapType → Prop where
  | mk {ht : HeapType} {final? : Option Final} {tus : List TypeUse} {ct : CompType} (unrolled : Spec.unrollht_ C ht = some (.SUB final? tus ct)) (one : tus.length ≤ 1)
      (supers : ∀ tu ∈ tus, Chained C tu.toHeapType)
      (same : ∀ tu ∈ tus, ∃ f us ct', Spec.unrollht_ C tu.toHeapType = some (.SUB f us ct') ∧ shapeOf ct' = shapeOf ct)
      (own : (∀ i, ht ≠ .REC i) → ∀ tu ∈ tus, ∀ j, tu ≠ .REC j) : Chained C ht

theorem chained_congr {C : Context} {a b : HeapType} (e : Spec.unrollht_ C a = Spec.unrollht_ C b) (n : ∀ i, a ≠ .REC i) : Chained C a → Chained C b
  | .mk unrolled one supers same own => .mk (e ▸ unrolled) one supers same fun _ => own n

/-! ## What validity says -/

/-- What validity says of the supertypes of the definition `k` of a group: there is at most one, a recursive index is one before `k`, and the shape is the same. -/
def HasGoodSupers (C : Context) (k : Nat) : SubType → Prop
  | .SUB _ tus ct => tus.length ≤ 1 ∧ ∀ tu ∈ tus, Spec.before tu k = true ∧ ∃ us ct', Spec.unrollht_ C tu.toHeapType = some (.SUB none us ct') ∧ shapeOf ct = shapeOf ct'

theorem hasGoodSupers {C : Context} {st : SubType} {k : Nat} (h : Spec.Subtype_ok2 C st (.OK k)) : HasGoodSupers C k st := by
  cases h with
  | @mk _ tus ct _ cts uss f one _ before len len' unroll _ sub =>
    refine ⟨one, fun tu m => ⟨before tu m, ?_⟩⟩
    rcases tus with _ | ⟨tu₀, _ | ⟨_, _⟩⟩
    · cases m
    · obtain ⟨ct₀, rfl⟩ := List.length_eq_one_iff.mp (by simpa using len)
      obtain ⟨us₀, rfl⟩ := List.length_eq_one_iff.mp (by simpa using len'.symm)
      obtain rfl : tu = tu₀ := by simpa using m
      exact ⟨us₀, ct₀, unroll ct₀ tu us₀ (by simp), shape_of_sub (sub ct₀ (by simp))⟩
    · simp at one

theorem group_ok {C : Context} : {sts : List SubType} → {k : Nat} → Spec.Rectype_ok2 C (.REC sts) (.OK k) → ∀ (j : Nat) (st : SubType), sts[j]? = some st → Spec.Subtype_ok2 C st (.OK (k + j))
  | [], _, _, _, _, e => by simp at e
  | s :: sts, k, h, j, st, e => by
    have parts : Spec.Subtype_ok2 C s (.OK k) ∧ Spec.Rectype_ok2 C (.REC sts) (.OK (k + 1)) := by
      generalize r : RecType.REC (s :: sts) = rt at h
      cases h with
      | empty => cases r
      | cons a b => cases r; exact ⟨a, b⟩
    cases j with
    | zero => obtain rfl : s = st := by simpa using e
              exact parts.1
    | succ j =>
      have := group_ok parts.2 j st (by simpa using e)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

/-- The definitions of one group, whose types from outside of it are known to be chained. -/
theorem chained_of_group {C C' : Context} {sts R : List SubType} (types : ∀ (x : Nat) (e : DefType), C'.TYPES[x]? = some e → C.TYPES[x]? = some e) (recs : C'.RECS = sts ++ R)
    (there : ∀ (x : Nat) (e : DefType), C'.TYPES[x]? = some e → Chained C e.toHeapType) (ok : ∀ (j : Nat) (st : SubType), sts[j]? = some st → HasGoodSupers C' j st)
    (inner : ∀ f tus ct, SubType.SUB f tus ct ∈ sts → ∀ d : DefType, d.toTypeUse ∈ tus → Chained C d.toHeapType) (i : Nat) : i < sts.length → Chained C (.DEF (.REC sts) i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro lt
    obtain ⟨⟨f, tus, ct⟩, e⟩ : ∃ st, sts[i]? = some st := ⟨_, List.getElem?_eq_getElem lt⟩
    obtain ⟨one, all⟩ := ok i _ e
    obtain ⟨ct₁, sub, unrolled⟩ := unrolldt_of_get e
    have both : ∀ tu ∈ tus, Chained C (unrolledUse (.REC sts) sts.length tu).toHeapType ∧
        ∃ g us ct', Spec.unrollht_ C (unrolledUse (.REC sts) sts.length tu).toHeapType = some (.SUB g us ct') ∧ shapeOf ct' = shapeOf ct₁ := by
      intro tu m
      obtain ⟨before, us, ct₂, un, same⟩ := all tu m
      rw [shape_of_subst sub]
      cases tu with
      | IDX x =>
        obtain ⟨d, t, u⟩ := Option.bind_eq_some_iff.mp (show C'.TYPES[x.toNat]?.bind Spec.unrolldt = _ from un)
        have own : Spec.unrollht_ C (.IDX x) = Spec.unrolldt d := by simp [Spec.unrollht_, types _ _ t]
        exact ⟨chained_congr (a := d.toHeapType) own.symm (fun _ h => by cases h) (there _ _ t), none, us, ct₂, own.trans u, same.symm⟩
      | DEF rt j => exact ⟨inner f tus ct (List.mem_of_getElem? e) ⟨rt, j⟩ m, none, us, ct₂, un, same.symm⟩
      | REC j =>
        have before : j < i := by simpa [Spec.before] using before
        have un : sts[j]? = some (.SUB none us ct₂) := by
          rw [← List.getElem?_append_left (l₂ := R) (by omega), ← recs]; exact un
        obtain ⟨ct₃, sub', un'⟩ := unrolldt_of_get un
        rw [unrolledUse, ite_eq_left (by omega)]
        exact ⟨ih j before (by omega), none, _, ct₃, un', by rw [shape_of_subst sub', same]⟩
    refine .mk unrolled (by simpa using one) (by simpa using fun tu m => (both tu m).1) (by simpa using fun tu m => (both tu m).2) fun _ tu m j e => ?_
    obtain ⟨tu₀, m₀, rfl⟩ := List.mem_map.mp m
    cases tu₀ with
    | IDX _ | DEF _ _ => cases e
    | REC k =>
      have : k < i := by simpa [Spec.before] using (all _ m₀).1
      rw [unrolledUse, ite_eq_left (by omega)] at e
      cases e

/-- What is to be shown of a definition that is valid with the types `T`: it is chained in every context that has them, if they are. -/
def IsChained (T : List DefType) (d : DefType) : Prop := ∀ C : Context, (∀ (x : Nat) (e : DefType), T[x]? = some e → C.TYPES[x]? = some e) →
  (∀ (x : Nat) (e : DefType), T[x]? = some e → Chained C e.toHeapType) → Chained C d.toHeapType

theorem isChained {C : Context} {d : DefType} (h : Spec.Deftype_ok C d) : IsChained C.TYPES d := by
  apply Spec.Deftype_ok.rec (motive_1 := fun _ _ _ => True) (motive_2 := fun _ _ _ => True) (motive_3 := fun _ _ _ => True)
    (motive_4 := fun C tu _ => ∀ d : DefType, tu = d.toTypeUse → IsChained C.TYPES d) (motive_5 := fun _ _ _ => True) (motive_6 := fun _ _ _ => True) (motive_7 := fun _ _ _ => True)
    (motive_8 := fun _ _ _ => True) (motive_9 := fun C st _ _ => ∀ f tus ct, st = .SUB f tus ct → ∀ d : DefType, d.toTypeUse ∈ tus → IsChained C.TYPES d)
    (motive_10 := fun C rt _ _ => ∀ sts, rt = .REC sts → ∀ f tus ct, SubType.SUB f tus ct ∈ sts → ∀ d : DefType, d.toTypeUse ∈ tus → IsChained C.TYPES d)
    (motive_11 := fun C d _ => IsChained C.TYPES d) (motive_12 := fun _ _ _ _ => True) (motive_13 := fun _ _ _ _ => True) (motive_14 := fun _ _ _ _ => True)
    (motive_15 := fun _ _ _ _ => True) (motive_16 := fun _ _ _ _ => True) (motive_17 := fun _ _ _ _ => True) (motive_18 := fun _ _ _ _ => True) (motive_19 := fun _ _ _ _ => True) (t := h)
  all_goals try (intros; trivial)
  · intro C d _ ih d' e
    obtain rfl : d = d' := by cases d; cases d'; cases e; rfl
    exact ih
  · intro C tus ct i cts uss f _ _ _ _ _ _ _ _ ih _ _ f' tus' ct' e d m
    cases e
    exact ih _ m d rfl
  · intro C i sts e f tus ct m
    cases e
    cases m
  · intro C s sts i _ _ ih₁ ih₂ all e f tus ct m d md
    cases e
    rcases List.mem_cons.mp m with h | h
    · exact ih₁ f tus ct h.symm d md
    · exact ih₂ sts rfl f tus ct h d md
  · intro C rt i n sts len ok e lt ih C' types there
    subst e
    subst len
    refine chained_of_group (C' := { C with RECS := sts ++ C.RECS }) types rfl there (fun j st e => ?_) (fun f tus ct m d md => ih sts rfl f tus ct m d md C' types there) i lt
    have := hasGoodSupers (group_ok ok j st e)
    rwa [Nat.zero_add] at this

/-! ## Contexts -/

/-- Every type that a context has is chained: those that it defines, and those of the recursive type around it. -/
structure ChainedContext (C : Context) : Prop where
  types : ∀ (x : Nat) (d : DefType), C.TYPES[x]? = some d → Chained C d.toHeapType
  recs : ∀ (i : Nat) (st : SubType), C.RECS[i]? = some st → Chained C (.REC i)

/-- The definitions of a valid context are chained: each is valid with those before it. -/
theorem chained_types {C : Context} (ok : ∀ (i : Nat) (d : DefType), C.TYPES[i]? = some d → ∃ C' m, m ≤ i ∧ C'.TYPES = C.TYPES.take m ∧ Spec.Deftype_ok C' d) (x : Nat) :
    ∀ d : DefType, C.TYPES[x]? = some d → Chained C d.toHeapType := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro d e
    obtain ⟨C', m, le, t, h⟩ := ok x d e
    have before (y : Nat) (e' : DefType) (at_ : C'.TYPES[y]? = some e') : y < x ∧ C.TYPES[y]? = some e' := by
      rw [t, List.getElem?_take] at at_
      split at at_
      · exact ⟨by omega, at_⟩
      · cases at_
    exact isChained h C (fun y e' m => (before y e' m).2) fun y e' m => ih y (before y e' m).1 e' (before y e' m).2

/-- The recursive type around a context is chained if each of its definitions has good supertypes, and the defined types among these are chained. -/
theorem chained_recs_of {C : Context} (types : ∀ (x : Nat) (d : DefType), C.TYPES[x]? = some d → Chained C d.toHeapType) (good : ∀ (i : Nat) (st : SubType), C.RECS[i]? = some st → HasGoodSupers C i st)
    (defs : ∀ (i : Nat) (f : Option Final) (tus : List TypeUse) (ct : CompType), C.RECS[i]? = some (.SUB f tus ct) → ∀ d : DefType, d.toTypeUse ∈ tus → Chained C d.toHeapType) (i : Nat) :
    ∀ st : SubType, C.RECS[i]? = some st → Chained C (.REC i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rintro ⟨f, tus, ct⟩ e
    obtain ⟨one, all⟩ := good i _ e
    refine .mk (ct := ct) (tus := tus) (final? := f) e one (fun tu m => ?_) (fun tu m => ?_) fun n => absurd rfl (n i)
    · obtain ⟨before, us, ct', un, _⟩ := all tu m
      cases tu with
      | IDX x =>
        obtain ⟨d, td, _⟩ := Option.bind_eq_some_iff.mp (show C.TYPES[x.toNat]?.bind Spec.unrolldt = _ from un)
        exact chained_congr (a := d.toHeapType) (by simp [Spec.unrollht_, DefType.toHeapType, TypeUse.toHeapType, td]) (fun _ h => by cases h) (types _ _ td)
      | DEF rt j => exact defs i f tus ct e ⟨rt, j⟩ m
      | REC j => exact ih j (by simpa [Spec.before] using before) _ un
    · obtain ⟨_, us, ct', un, s⟩ := all tu m
      exact ⟨none, us, ct', un, s.symm⟩

theorem chained_recs {C C' : Context} (types : ∀ (x : Nat) (d : DefType), C.TYPES[x]? = some d → Chained C d.toHeapType) (t : C'.TYPES = C.TYPES) (r : C'.RECS = C.RECS)
    (ok : ∀ (i : Nat) (st : SubType), C.RECS[i]? = some st → Spec.Subtype_ok2 C' st (.OK i)) : ∀ (i : Nat) (st : SubType), C.RECS[i]? = some st → Chained C (.REC i) := by
  have same (ht : HeapType) : Spec.unrollht_ C' ht = Spec.unrollht_ C ht := by cases ht <;> simp [Spec.unrollht_, t, r]
  refine chained_recs_of types (fun i ⟨f, tus, ct⟩ e => ?_) fun i f tus ct e d m => ?_
  · obtain ⟨one, all⟩ := hasGoodSupers (ok i _ e)
    exact ⟨one, fun tu m => have ⟨before, us, ct', un, s⟩ := all tu m; ⟨before, us, ct', same _ ▸ un, s⟩⟩
  · have valid : Spec.Typeuse_ok C' d.toTypeUse := by cases ok i _ e with | mk _ all => exact all _ m
    generalize g : d.toTypeUse = tu at valid
    cases valid with
    | typeidx | rec_ => cases d; cases g
    | @deftype _ d' h =>
      obtain rfl : d = d' := by cases d; cases d'; cases g; rfl
      exact isChained h C (fun x e' m => t ▸ m) fun x e' m => types x e' (t ▸ m)

/-- A context has all that another one has: the definitions of that one are its own, at the same places. -/
def Extends (C' C : Context) : Prop := ∀ ht st, Spec.unrollht_ C ht = some st → Spec.unrollht_ C' ht = some st

theorem Chained.mono {C C' : Context} (e : Extends C' C) {ht : HeapType} (h : Chained C ht) : Chained C' ht := by
  induction h with
  | mk un one _ same own ih => exact .mk (e _ _ un) one ih (fun tu m => have ⟨f, us, ct', un', s⟩ := same tu m; ⟨f, us, ct', e _ _ un', s⟩) own

/-- The other way round to `group_ok`: a group is valid if each of its definitions is, at its place. -/
theorem group_of_all {C : Context} : (sts : List SubType) → (k : Nat) → (∀ (j : Nat) (st : SubType), sts[j]? = some st → Spec.Subtype_ok2 C st (.OK (k + j))) → Spec.Rectype_ok2 C (.REC sts) (.OK k)
  | [], _, _ => .empty
  | st :: sts, k, h => .cons (h 0 st rfl) (group_of_all sts (k + 1) fun j st' e => by have := h (j + 1) st' (by simpa using e); rwa [Nat.add_assoc, Nat.add_comm 1 j])

/-- Two contexts that the rules for types can't tell apart: they only read the types of a context and the recursive type that is around. -/
def SameTypes (C' C : Context) : Prop := C'.TYPES = C.TYPES ∧ C'.RECS = C.RECS

/-- What a context has to say of its types: each is valid with those before it, or the first ones of them, and without a recursive type around, and so is each definition of the recursive type that is around. `Spec.Context_ok` says it (`validTypes`), and asks for more that a
module need not have: that each function takes one value and gives one (`docs/spec-issues/wasm-context-of-functions.md`). -/
structure ValidTypes (C : Context) : Prop where
  types : ∀ (i : Nat) (d : DefType), C.TYPES[i]? = some d → ∃ C' m, m ≤ i ∧ C'.TYPES = C.TYPES.take m ∧ C'.RECS = [] ∧ Spec.Deftype_ok C' d
  recs : ∃ C', SameTypes C' C ∧ ∀ (i : Nat) (st : SubType), C.RECS[i]? = some st → Spec.Subtype_ok2 C' st (.OK i)

theorem validTypes {C : Context} (h : Spec.Context_ok C) : ValidTypes C := by
  obtain ⟨_, _, e, _, _, types, recs, _⟩ := h
  have t := congrArg Context.TYPES e
  have r := congrArg Context.RECS e
  have valid := fun i st m => recs st i (List.mk_mem_zipIdx_iff_getElem?.mpr m)
  refine ⟨fun i d m => ⟨_, i, Nat.le_refl i, by rw [t]; rfl, rfl, types d i (List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [t] at m; exact m))⟩, _, ⟨?_, ?_⟩, fun i st m => valid i st (by rw [r] at m; exact m)⟩
  · exact t.symm
  · exact r.symm

/-- spec 016 FR9: where the types of a context are valid, every type that is named has a chain of supertypes that ends. -/
theorem chainedContext {C : Context} (h : ValidTypes C) : ChainedContext C :=
  have own := chained_types fun i d m => have ⟨C', n, le, t, _, ok⟩ := h.types i d m; ⟨C', n, le, t, ok⟩
  have ⟨_, same, ok⟩ := h.recs
  ⟨own, chained_recs own same.1 same.2 ok⟩

end Wasm.Types
