import Wasm.Document
import Wasm.Steps.Memories
import Wasm.Steps.Tables
import Wasm.Steps.Types

/-!
# What the machine finds under the document's names

The source has a function for each thing that an address or an index of the current instance leads to, and one for a type that is closed or instantiated. The machine has arrays for the store and keeps the types of a module closed.
Here each of the source's functions is what the machine finds (spec 016 FR16).
-/

namespace Wasm.Machine

open Steps Types

variable {c : Config} {P : Choices}

/-- What the machine finds at an address and by the index of a function is what the document's functions of the same names give: "auxiliary functions" on a state (`exec/runtime.rst`). -/
def Finds (c : Config) : Prop :=
  (∀ a, typeOfRef c.store (.REF_FUNC_ADDR a) = (Spec.funcinst c.state a).map fun i => .REF none i.TYPE.toHeapType) ∧
  (∀ a, typeOfRef c.store (.REF_STRUCT_ADDR a) = (Spec.structinst c.state a).map fun i => .REF none i.TYPE.toHeapType) ∧
  (∀ a, c.arrayLength a = (Spec.arrayinst c.state a).map fun i => i.FIELDS.length) ∧
  (∀ x a, fieldsIf c.frame.home.tags c.store.exns[a]? x = (Spec.exninst c.state a).bind fun e => ((Spec.moduleinst c.state).TAGS[x.toNat]?).bind fun t => if e.TAG = t then some e.FIELDS else none) ∧
  ∀ x, ((Spec.moduleinst c.state).FUNCS[x.toNat]?).bind (fun a => typeOfRef c.store (.REF_FUNC_ADDR a)) = (Spec.func c.state x).map fun i => .REF none i.TYPE.toHeapType

theorem found {α β : Type} (as : Array α) (f : α → β) (a : Nat) : (as.toList.map f)[a]? = (as[a]?).map f := by rw [List.getElem?_map, Array.getElem?_toList]

/-- spec 016 FR16: **addresses and indices lead to the same.** -/
theorem finds (c : Config) : Finds c := by
  have funcs (a : Nat) : Spec.funcinst c.state a = (c.store.funcs[a]?).map (Function.spec c.store.instances) := found _ _ _
  have structs (a : Nat) : Spec.structinst c.state a = (c.store.structs[a]?).map Struct.spec := found _ _ _
  have arrays (a : Nat) : Spec.arrayinst c.state a = (c.store.arrays[a]?).map Arr.spec := found _ _ _
  have exns (a : Nat) : Spec.exninst c.state a = (c.store.exns[a]?).map Exn.spec := found _ _ _
  refine ⟨fun a => by rw [funcs, Option.map_map]; rfl, fun a => by rw [structs, Option.map_map]; rfl, fun a => ?_, fun x a => ?_, fun x => ?_⟩
  · rw [arrays, Option.map_map]
    exact congrArg (fun f => (c.store.arrays[a]?).map f) (funext fun i => (Array.length_toList).symm)
  · rw [exns]
    show _ = ((c.store.exns[a]?).map Exn.spec).bind fun e => (c.frame.home.tags.toList[x.toNat]?).bind _
    rw [Array.getElem?_toList]
    unfold fieldsIf
    cases c.store.exns[a]? <;> rfl
  · show (c.frame.home.funcs.toList[x.toNat]?).bind _ = ((c.frame.home.funcs.toList[x.toNat]?).bind (Spec.funcinst c.state)).map _
    rw [Option.map_bind]
    exact Option.bind_congr fun a _ => by show _ = (Spec.funcinst c.state a).map _; rw [funcs, Option.map_map]; rfl

/-! ## Types -/

/-- spec 016 FR16: the heap type that the machine closes with the types of an instance is the one that the source's substitution gives for all indices. -/
theorem closeVal_subst {ts : Array DefType} (small : ts.size ≤ 2 ^ 32) {t : ValType} (known : ∀ n x, t = .REF n (.IDX x) → x.toNat < ts.size) : closeVal ts t = Spec.subst_all_valtype t (ts.toList.map DefType.toTypeUse) := by
  have all : Spec.subst_all_valtype t (ts.toList.map DefType.toTypeUse) = some (t.subst (closing ts.toList)) := by
    unfold Spec.subst_all_valtype
    simp only [Option.bind_eq_bind]
    exact Validation.subst_all_any (g := fun σ => t.subst σ) (fun tvs tus h => subst_valtype_eq t h) (by simpa using small)
  rw [all]
  cases t with
  | REF n a =>
    cases a with
    | IDX x =>
      have less := known n x rfl
      have e : ts[x.toNat]? = some ts[x.toNat] := Array.getElem?_eq_getElem less
      have e' : ts.toList[x.toNat]? = some ts[x.toNat] := by rw [Array.getElem?_toList, e]
      simp only [closeVal, closeHeap, e, Option.map_some, ValType.subst, HeapType.subst, closing, e', Option.getD_some]
      cases ts[x.toNat]; rfl
    | DEF rt i =>
      have := subst_all_deftype_eq ⟨rt, i⟩ (ds := ts.toList) (by simpa using small)
      simp only [closeVal, closeHeap, this, Option.map_some]; rfl
    | _ => rfl
  | _ => rfl

/-- spec 016 FR16: **a type is instantiated** in a module instance as the machine closes it: "by substituting each type index occurring in it with the corresponding defined type". -/
theorem inst_valtype_eq {i : Instance} (small : i.types.size ≤ 2 ^ 32) {t : ValType} (known : ∀ n x, t = .REF n (.IDX x) → x.toNat < i.types.size) : closeVal i.types t = Spec.inst_valtype i.spec t := closeVal_subst small known

/-- spec 016 FR16: **a type is closed** relative to a context as validation closes it, with the closures of the context's types. -/
theorem clos_valtype_eq {C : Wasm.Context} {cs : List DefType} (k : Closures C cs) {t : ValType} (f : FitVal C t) : closeVal cs.toArray t = Spec.clos_valtype C t := by
  rw [closeVal_eq k f]
  unfold Spec.clos_valtype
  rw [k.clos]
  simp only [Option.bind_eq_bind, Option.bind_some]
  unfold Spec.subst_all_valtype
  simp only [Option.bind_eq_bind]
  exact (Validation.subst_all_any (g := fun σ => t.subst σ) (fun tvs tus h => subst_valtype_eq t h) k.small).symm

/-! ## Operators on the lanes of a vector -/

attribute [local irreducible] Spec.lanes_ Spec.inv_lanes_

/-- spec 016 FR1: **operators on sequences.** "Numeric operators are lifted to input sequences by applying the operator element-wise, returning a sequence of results": what the machine applies to the lanes of a vector is that. -/
theorem lanes1_lifted {sh : Shape} {f : Lane_ (Spec.lanetype sh) → Option (Results (Lane_ (Spec.lanetype sh)))} {v : V128} {r : Results V128} : lanes1 sh f v = some r ↔
    ∃ cs rs, Spec.lanes_ sh v = some cs ∧ (rs.length = cs.length ∧ ∀ i, (h : i < cs.length) → (h' : i < rs.length) → f cs[i] = some rs[i]) ∧ r = ofLanes sh rs := by
  unfold lanes1
  constructor
  · intro h
    obtain ⟨cs, e, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs, e', h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨cs, rs, e, Document.lifted.mp e', (Option.some.inj h).symm⟩
  · rintro ⟨cs, rs, e, l, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨cs, e, Option.bind_eq_some_iff.mpr ⟨rs, Document.lifted.mpr l, rfl⟩⟩

/-- spec 016 FR1: "When there are multiple inputs, they must be of equal length", and two vectors of a shape are: the operator is applied to the pair of lanes at each place. -/
theorem lanes2_lifted {sh : Shape} {f : Lane_ (Spec.lanetype sh) → Lane_ (Spec.lanetype sh) → Option (Results (Lane_ (Spec.lanetype sh)))} {v_1 v_2 : V128} {r : Results V128} : lanes2 sh f v_1 v_2 = some r ↔
    ∃ cs_1 cs_2 rs, Spec.lanes_ sh v_1 = some cs_1 ∧ Spec.lanes_ sh v_2 = some cs_2 ∧ cs_1.length = cs_2.length ∧
      (rs.length = cs_1.length ∧ ∀ i, (h : i < cs_1.length) → (h_2 : i < cs_2.length) → (h' : i < rs.length) → f cs_1[i] cs_2[i] = some rs[i]) ∧ r = ofLanes sh rs := by
  unfold lanes2
  constructor
  · intro h
    obtain ⟨cs_1, e₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cs_2, e₂, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs, e', h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    have same : cs_1.length = cs_2.length := (Document.lanes_length e₁).trans (Document.lanes_length e₂).symm
    obtain ⟨l, each⟩ := Document.lifted.mp e'
    have size : (cs_1.zip cs_2).length = cs_1.length := (Document.lifted_to_pairs cs_1 cs_2 same).1
    refine ⟨cs_1, cs_2, rs, e₁, e₂, same, ⟨l.trans size, fun i h h_2 h' => ?_⟩, rfl⟩
    have := each i (by omega) h'
    rwa [List.getElem_zip] at this
  · rintro ⟨cs_1, cs_2, rs, e₁, e₂, same, ⟨l, each⟩, rfl⟩
    have size : (cs_1.zip cs_2).length = cs_1.length := (Document.lifted_to_pairs cs_1 cs_2 same).1
    refine Option.bind_eq_some_iff.mpr ⟨cs_1, e₁, Option.bind_eq_some_iff.mpr ⟨cs_2, e₂, Option.bind_eq_some_iff.mpr ⟨rs, Document.lifted.mpr ⟨by omega, fun i h h' => ?_⟩, rfl⟩⟩⟩
    rw [List.getElem_zip]; exact each i (by omega) (by omega) h'

end Wasm.Machine
