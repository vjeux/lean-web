import Wasm.Steps.Tables

/-!
# Structures and arrays

(spec 016 FR16)
-/

namespace Wasm.Machine

open Steps Types

variable {H : Host} {P : Profile} {c : Config}

/-! ## The types of a module -/

theorem type_eq (x : Idx) : Spec.type c.state x = c.frame.home.types[x.toNat]? := Array.getElem?_toList

theorem expand_iff {dt : DefType} {ct : CompType} : Spec.Expand dt ct ↔ expand dt = some ct := by
  unfold expand
  constructor
  · rintro ⟨h⟩; rw [h]; rfl
  · intro h
    obtain ⟨st, u, e⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨f, tus, ct'⟩ := st
    cases e; exact .mk u

/-- What the type `x` stands for. -/
theorem stands_iff (t : TypesOf c.frame.home) {x : Idx} {ct : CompType} : c.frame.home.shapes[x.toNat]? = some ct ↔ ∃ dt, Spec.type c.state x = some dt ∧ Spec.Expand dt ct := by
  rw [t.shapes, type_eq]
  simp only [Option.bind_eq_some_iff, expand_iff]

/-- The fields of a structure type, as the source writes them. -/
def fieldTypes (muts : List (Option Mut)) (zts : List StorageType) : List FieldType := (muts.zip zts).map fun (m, zt) => .mk m zt

def storageOf : FieldType → StorageType
  | .mk _ zt => zt

theorem fieldTypes_storage {muts : List (Option Mut)} {zts : List StorageType} (h : muts.length = zts.length) : (fieldTypes muts zts).map storageOf = zts := by
  unfold fieldTypes
  rw [List.map_map]
  induction muts generalizing zts with
  | nil => cases zts <;> simp at h ⊢
  | cons m muts ih => cases zts with
    | nil => simp at h
    | cons zt zts => simp only [List.zip_cons_cons, List.map_cons, Function.comp, storageOf]; rw [ih (by simpa using h)]

/-- Every list of field types is such a one. -/
theorem fieldTypes_all : ∀ fts : List FieldType, ∃ muts zts, muts.length = zts.length ∧ fts = fieldTypes muts zts
  | [] => ⟨[], [], rfl, rfl⟩
  | .mk m zt :: fts => by
    obtain ⟨muts, zts, l, h⟩ := fieldTypes_all fts
    exact ⟨m :: muts, zt :: zts, by simp [l], by simp only [h, fieldTypes, List.zip_cons_cons, List.map_cons]⟩

/-- The structure type `x`: what the source asks of it. -/
theorem struct_type (t : TypesOf c.frame.home) {x : Idx} {muts : List (Option Mut)} {zts : List StorageType} {dt : DefType} (h : Spec.type c.state x = some dt) (e : Spec.Expand dt (.STRUCT (fieldTypes muts zts))) :
    c.fields? x = some (fieldTypes muts zts) := by
  unfold Config.fields?; rw [(stands_iff t).mpr ⟨dt, h, e⟩]

theorem struct_type' (t : TypesOf c.frame.home) {x : Idx} {fts : List FieldType} (h : c.fields? x = some fts) :
    ∃ dt muts zts, Spec.type c.state x = some dt ∧ muts.length = zts.length ∧ Spec.Expand dt (.STRUCT (fieldTypes muts zts)) ∧ fts = fieldTypes muts zts := by
  unfold Config.fields? at h
  cases e : c.frame.home.shapes[x.toNat]? with
  | none => rw [e] at h; cases h
  | some ct =>
    rw [e] at h
    cases ct with
    | STRUCT fts' =>
      cases h
      obtain ⟨dt, a, b⟩ := (stands_iff t).mp e
      obtain ⟨muts, zts, l, rfl⟩ := fieldTypes_all fts
      exact ⟨dt, muts, zts, a, l, b, rfl⟩
    | _ => cases h

/-- The array type `x`. -/
theorem array_type (t : TypesOf c.frame.home) {x : Idx} {zt : StorageType} : c.element? x = some zt ↔ ∃ dt m, Spec.type c.state x = some dt ∧ Spec.Expand dt (.ARRAY (.mk m zt)) := by
  constructor
  · intro h
    unfold Config.element? at h
    cases e : c.frame.home.shapes[x.toNat]? with
    | none => rw [e] at h; cases h
    | some ct =>
      rw [e] at h
      cases ct with
      | ARRAY ft =>
        obtain ⟨m, zt'⟩ := ft
        cases h
        obtain ⟨dt, a, b⟩ := (stands_iff t).mp e
        exact ⟨dt, m, a, b⟩
      | _ => cases h
  · rintro ⟨dt, m, a, b⟩
    unfold Config.element?; rw [(stands_iff t).mpr ⟨dt, a, b⟩]

/-! ## The store -/

theorem structs_eq (a : Nat) : (Spec.s c.state).STRUCTS[a]? = (c.store.structs[a]?).map Struct.spec := by
  show (c.store.structs.toList.map Struct.spec)[a]? = _; rw [List.getElem?_map, Array.getElem?_toList]

theorem arrays_eq (a : Nat) : (Spec.s c.state).ARRAYS[a]? = (c.store.arrays[a]?).map Arr.spec := by
  show (c.store.arrays.toList.map Arr.spec)[a]? = _; rw [List.getElem?_map, Array.getElem?_toList]

theorem arrayLength_eq (a : Nat) : c.arrayLength a = (c.store.arrays[a]?).map (·.fields.size) := rfl

/-- An array of the source, by the machine's. -/
theorem is_array {a : Nat} {ai : ArrayInst} (h : (Spec.s c.state).ARRAYS[a]? = some ai) : ∃ r, c.store.arrays[a]? = some r ∧ ai = r.spec ∧ ai.FIELDS.length = r.fields.size := by
  rw [arrays_eq] at h
  obtain ⟨r, e, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨r, e, rfl, Array.length_toList⟩

/-! ## Operands -/

theorem int?_eq (n : Num_ .I32) : int? (.CONST .I32 n) = some n.toNat := rfl

theorem int?_some {v : Val} {n : Nat} (h : int? v = some n) : ∃ k : Num_ .I32, v = .CONST .I32 k ∧ k.toNat = n := by
  cases v with
  | CONST nt k => cases nt with
    | I32 => cases h; exact ⟨k, rfl, rfl⟩
    | _ => cases h
  | _ => cases h

theorem array?_some {v : Val} {a? : Option Nat} (h : array? v = some a?) : (v = .REF_NULL_ADDR ∧ a? = none) ∨ ∃ a, v = .REF_ARRAY_ADDR a ∧ a? = some a := by
  cases v <;> cases h
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨_, rfl, rfl⟩

theorem struct?_some {v : Val} {a? : Option Nat} (h : struct? v = some a?) : (v = .REF_NULL_ADDR ∧ a? = none) ∨ ∃ a, v = .REF_STRUCT_ADDR a ∧ a? = some a := by
  cases v <;> cases h
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨_, rfl, rfl⟩

theorem toNat_inj {m n : Num_ .I32} (h : m.toNat = n.toNat) : m = n := BitVec.eq_of_toNat_eq h

/-! ## Structures -/

theorem split_iff : ∀ {n : Nat} {vs taken below : List Val}, split n vs = some (taken, below) ↔ vs = taken ++ below ∧ taken.length = n
  | 0, vs, taken, below => by
    simp only [split, Option.some.injEq, Prod.mk.injEq, List.length_eq_zero_iff]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | n + 1, [], taken, below => by
    simp only [split, reduceCtorEq, false_iff]
    rintro ⟨e, l⟩; cases taken with
    | nil => cases l
    | cons => cases e
  | n + 1, v :: vs, taken, below => by
    simp only [split, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨t, b, h, rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := split_iff.mp h
      exact ⟨rfl, rfl⟩
    · rintro ⟨e, l⟩
      cases taken with
      | nil => cases l
      | cons t taken => cases e; exact ⟨taken, below, split_iff.mpr ⟨rfl, by simpa using l⟩, rfl, rfl⟩

theorem mapM_len {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], _, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, _, ys', h, e⟩ := h
    cases e; simp [mapM_len h]

/-- Each value into its field: in the source's order of the pairs, and in the machine's. -/
theorem fields_packed : ∀ {muts : List (Option Mut)} {zts : List StorageType} (_ : muts.length = zts.length) (vs : List Val),
    ((fieldTypes muts zts).zip vs).mapM (fun (.mk _ zt, v) => Spec.packfield_ zt v) = (vs.zip zts).mapM fun (v, zt) => Spec.packfield_ zt v
  | [], [], _, vs => by simp [fieldTypes]
  | m :: muts, zt :: zts, h, [] => by simp [fieldTypes]
  | m :: muts, zt :: zts, h, v :: vs => by
    have := fields_packed (muts := muts) (zts := zts) (by simpa using h) vs
    simp only [fieldTypes, List.zip_cons_cons, List.map_cons, List.mapM_cons] at this ⊢
    rw [← this]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

theorem state_struct (s : Struct) (vs : List Val) : ((c.mapStructs (·.push s)).put vs).state = Spec.add_structinst c.state s.spec := by
  obtain ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  simp only [Config.state, Config.mapStructs, Config.put, Spec.add_structinst, Spec.sof, Spec.fof, Spec.store, Spec.frame, Store.spec, Array.toList_push, List.map_append, List.map_cons, List.map_nil]; rfl

theorem structs_size : (Spec.s c.state).STRUCTS.length = c.store.structs.size := by show (c.store.structs.toList.map Struct.spec).length = _; rw [List.length_map, Array.length_toList]

theorem rest_struct (s : Struct) (vs : List Val) : ((c.mapStructs (·.push s)).put vs).frame.code = c.frame.code ∧ ((c.mapStructs (·.push s)).put vs).frame.arity = c.frame.arity ∧
    ((c.mapStructs (·.push s)).put vs).frame.blocks = c.frame.blocks ∧ ((c.mapStructs (·.push s)).put vs).callers = c.callers := ⟨rfl, rfl, rfl, rfl⟩

theorem right_struct_new (t : TypesOf c.frame.home) {x : Idx} : Right H P.choices c (.STRUCT_NEW x) (structNew c x c.frame.vals) := by
  have only {vs z' o} (r : Redex H P.choices c.state vs (.STRUCT_NEW x) z' o) : ∃ dt muts zts fields, c.frame.home.types[x.toNat]? = some dt ∧ muts.length = zts.length ∧ c.fields? x = some (fieldTypes muts zts) ∧
      vs.length = zts.length ∧ (vs.zip zts).mapM (fun (v, zt) => Spec.packfield_ zt v) = some fields ∧ z' = Spec.add_structinst c.state ⟨dt, fields⟩ ∧ o = [.REF_STRUCT_ADDR c.store.structs.size] := by
    cases r with
    | struct_new _ type _ len exp addr many pack inst =>
      subst inst addr
      exact ⟨_, _, _, _, (type_eq x).symm.trans type, len, struct_type t type exp, many, pack, rfl, by rw [structs_size]⟩
  cases f : c.fields? x with
  | none =>
    have : structNew c x c.frame.vals = none := by unfold structNew; rw [f]; rfl
    rw [this]
    refine right_none fun ws vs z' o _ r => ?_
    obtain ⟨_, _, _, _, _, _, f', _⟩ := only r
    rw [f] at f'; cases f'
  | some fts =>
    obtain ⟨dt, muts, zts, type, len, exp, rfl⟩ := struct_type' t f
    have many : (fieldTypes muts zts).length = zts.length := by simp [fieldTypes, len]
    cases s : split zts.length c.frame.vals with
    | none =>
      have : structNew c x c.frame.vals = none := by unfold structNew; rw [f]; simp only [Option.bind_eq_bind, Option.bind_some, many, s, Option.bind_none]
      rw [this]
      refine right_none fun ws vs z' o e r => ?_
      obtain ⟨_, muts', zts', _, _, len', f', l, _⟩ := only r
      rw [f] at f'
      have same := congrArg List.length (Option.some.inj f')
      rw [many, show (fieldTypes muts' zts').length = zts'.length by simp [fieldTypes, len']] at same
      have := split_iff.mpr ⟨e, show vs.reverse.length = zts.length by rw [List.length_reverse, l, same]⟩
      rw [s] at this; cases this
    | some p =>
      obtain ⟨taken, below⟩ := p
      obtain ⟨e, l⟩ := split_iff.mp s
      have step : structNew c x c.frame.vals = ((taken.reverse.zip zts).mapM fun (v, zt) => Spec.packfield_ zt v).map fun (fields : List FieldVal) => .step ((c.mapStructs (·.push ⟨dt, fields.toArray⟩)).put (.REF_STRUCT_ADDR c.store.structs.size :: below)) := by
        unfold structNew
        rw [f]
        simp only [Option.bind_eq_bind, Option.bind_some, many, s, Config.newStruct, (type_eq x).symm.trans type]
        refine (congrArg (Option.bind · _) (fields_packed len taken.reverse)).trans ?_
        cases (taken.reverse.zip zts).mapM fun (v, zt) => Spec.packfield_ zt v <;> rfl
      rw [step]
      have alike {ws vs z' o} (e' : c.frame.vals = vs.reverse ++ ws) (r : Redex H P.choices c.state vs (.STRUCT_NEW x) z' o) : vs = taken.reverse ∧ ws = below ∧
          ∃ fields, (taken.reverse.zip zts).mapM (fun (v, zt) => Spec.packfield_ zt v) = some fields ∧ z' = Spec.add_structinst c.state ⟨dt, fields⟩ ∧ o = [.REF_STRUCT_ADDR c.store.structs.size] := by
        obtain ⟨dt', muts', zts', fields, type', len', f', l', pack, rfl, rfl⟩ := only r
        cases ((type_eq x).symm.trans type).symm.trans type'
        rw [f] at f'
        have same := congrArg (List.map storageOf) (Option.some.inj f')
        rw [fieldTypes_storage len, fieldTypes_storage len'] at same
        subst same
        have : split zts.length c.frame.vals = some (vs.reverse, ws) := split_iff.mpr ⟨e', by rw [List.length_reverse, l']⟩
        cases s.symm.trans this
        rw [List.reverse_reverse]
        exact ⟨rfl, rfl, fields, pack, rfl, rfl⟩
      cases pack : (taken.reverse.zip zts).mapM fun (v, zt) => Spec.packfield_ zt v with
      | none =>
        refine right_none fun ws vs z' o e' r => ?_
        obtain ⟨_, _, fields, pack', _⟩ := alike e' r
        rw [pack] at pack'; cases pack'
      | some fields =>
        refine ⟨fun ws' vs' z' o e' r => ?_, fun _ _ _ => ⟨below, taken.reverse, _, _, by rw [List.reverse_reverse]; exact e, .struct_new (by rw [List.length_reverse]) type (by rw [len, l]) len exp structs_size.symm (by rw [List.length_reverse]; exact l) pack rfl⟩,
          fun cs h => by cases h⟩
        obtain ⟨rfl, rfl, fields', pack', rfl, rfl⟩ := alike e' r
        cases pack.symm.trans pack'
        refine ⟨_, rfl, by rw [state_struct]; rfl, ⟨[.REF_STRUCT_ADDR c.store.structs.size], [], rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem storage_at {muts : List (Option Mut)} {zts : List StorageType} (h : muts.length = zts.length) (i : Nat) : ((fieldTypes muts zts)[i]?).map storageOf = zts[i]? := by
  rw [← List.getElem?_map, fieldTypes_storage h]

/-- The type of a field of a structure type. -/
def Config.fieldAt? (c : Config) (x : Idx) (i : Nat) : Option StorageType := ((c.fields? x).bind (·[i]?)).map storageOf

theorem fieldAt_iff (t : TypesOf c.frame.home) {x : Idx} {i : Nat} {zt : StorageType} : c.fieldAt? x i = some zt ↔
    ∃ dt muts zts, Spec.type c.state x = some dt ∧ muts.length = zts.length ∧ Spec.Expand dt (.STRUCT (fieldTypes muts zts)) ∧ zts[i]? = some zt := by
  unfold Config.fieldAt?
  constructor
  · intro h
    cases f : c.fields? x with
    | none => rw [f] at h; cases h
    | some fts =>
      obtain ⟨dt, muts, zts, type, len, exp, rfl⟩ := struct_type' t f
      rw [f, Option.bind_some, storage_at len] at h
      exact ⟨dt, muts, zts, type, len, exp, h⟩
  · rintro ⟨dt, muts, zts, type, len, exp, h⟩
    rw [struct_type t type exp, Option.bind_some, storage_at len]; exact h

theorem right_struct_get (t : TypesOf c.frame.home) {sx? : Option Sx} {x : Idx} {i : FieldIdx} : Right H P.choices c (.STRUCT_GET sx? x i) (structGet c sx? x i.toNat c.frame.vals) := by
  have only {vs z' o} (r : Redex H P.choices c.state vs (.STRUCT_GET sx? x i) z' o) : z' = c.state ∧ ((vs = [.REF_NULL_ADDR] ∧ o = [.TRAP]) ∨ ∃ a s zt f v, vs = [.REF_STRUCT_ADDR a] ∧ c.fieldAt? x i.toNat = some zt ∧
      c.store.structs[a]? = some s ∧ s.fields[i.toNat]? = some f ∧ Spec.unpackfield_ zt sx? f = some v ∧ o = [v.toInstr]) := by
    cases r with
    | struct_get_null => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    | struct_get_struct type len exp zt inst field unpack =>
      rw [structs_eq] at inst
      obtain ⟨s, e, rfl⟩ := Option.map_eq_some_iff.mp inst
      refine ⟨rfl, .inr ⟨_, s, _, _, _, rfl, (fieldAt_iff t).mpr ⟨_, _, _, type, len, exp, zt⟩, e, ?_, unpack, rfl⟩⟩
      rw [← Array.getElem?_toList]; exact field
  generalize h : c.frame.vals = vals
  rcases vals with _ | ⟨r, vs⟩
  · refine right_none fun ws vs z' o e r => ?_
    rw [h] at e
    obtain ⟨_, ⟨rfl, _⟩ | ⟨_, _, _, _, _, rfl, _⟩⟩ := only r <;> cases e
  · cases s : struct? r with
    | none =>
      have : structGet c sx? x i.toNat (r :: vs) = none := by unfold structGet; simp only [s, Option.bind_eq_bind, Option.bind_none]
      rw [this]
      refine right_none fun ws vs z' o e r' => ?_
      rw [h] at e
      obtain ⟨_, ⟨rfl, _⟩ | ⟨_, _, _, _, _, rfl, _⟩⟩ := only r' <;> cases e <;> cases s
    | some a? =>
      rcases struct?_some s with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩
      · refine right_trap (vs := [.REF_NULL_ADDR]) h .struct_get_null (fun ws' vs' z' o e r => ?_) (why := .nullStructure) rfl
        rw [h] at e
        obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, _⟩⟩ := only r
        · exact ⟨rfl, rfl⟩
        · cases e
      · have step : structGet c sx? x i.toNat (.REF_STRUCT_ADDR a :: vs) = ((c.fieldAt? x i.toNat).bind fun zt => ((c.store.structs[a]?).bind (·.fields[i.toNat]?)).bind (Spec.unpackfield_ zt sx?)).map fun v => .step (c.put (v :: vs)) := by
          unfold structGet Config.fieldAt?
          simp only [struct?, Option.bind_eq_bind, Option.bind_some]
          cases c.fields? x with
          | none => rfl
          | some fts =>
            simp only [Option.bind_some]
            cases fts[i.toNat]? with
            | none => rfl
            | some ft =>
              obtain ⟨m, zt⟩ := ft
              simp only [Option.bind_some, Option.map_some, storageOf]
              cases c.store.structs[a]? with
              | none => rfl
              | some s =>
                simp only [Option.bind_some]
                cases s.fields[i.toNat]? with
                | none => rfl
                | some f => simp only [Option.bind_some]; cases Spec.unpackfield_ zt sx? f <;> rfl
        rw [step]
        refine right_value (vs := [.REF_STRUCT_ADDR a]) (below := vs) h _ (fun ws' vs' z' o e r => ?_) fun v got => ?_
        · rw [h] at e
          obtain ⟨rfl, ⟨rfl, _⟩ | ⟨_, s, zt, f, v, rfl, h₁, h₂, h₃, h₄, rfl⟩⟩ := only r
          · cases e
          · cases e; exact ⟨rfl, rfl, v, by rw [h₁, Option.bind_some, h₂, Option.bind_some, h₃, Option.bind_some, h₄], rfl⟩
        · obtain ⟨zt, h₁, got⟩ := Option.bind_eq_some_iff.mp got
          obtain ⟨f, h₂, h₃⟩ := Option.bind_eq_some_iff.mp got
          obtain ⟨s, h₄, h₅⟩ := Option.bind_eq_some_iff.mp h₂
          obtain ⟨dt, muts, zts, type, len, exp, at_⟩ := (fieldAt_iff t).mp h₁
          exact .struct_get_struct type len exp at_ (by rw [structs_eq, h₄]; rfl) (by show s.fields.toList[i.toNat]? = _; rw [Array.getElem?_toList]; exact h₅) h₃

/-- The machine with another structure at a place that has one. -/
theorem state_structs {a : Nat} {s : Struct} (h : c.store.structs[a]? = some s) (f : Struct → Struct) :
    (c.mapStructs (·.modify a f)).state = ⟨{ c.state.store with STRUCTS := c.state.store.STRUCTS.set a (f s).spec }, c.state.frame⟩ := by
  obtain ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  obtain ⟨less, rfl⟩ := Array.getElem?_eq_some_iff.mp h
  simp only [Config.state, Config.mapStructs, Store.spec, State.mk.injEq, and_true]
  rw [modify_toList less, List.map_set]

theorem with_struct_eq (a i : Nat) (f : FieldVal) (vs : List Val) : Spec.with_struct c.state a i f = (c.store.structs[a]?).bind fun s =>
    if i < s.fields.size then some ((c.put vs).mapStructs (·.modify a fun ⟨type, fields⟩ => ⟨type, fields.set! i f⟩)).state else none := by
  show ((c.store.structs.toList.map Struct.spec)[a]?).bind _ = _
  rw [List.getElem?_map, Array.getElem?_toList]
  cases e : c.store.structs[a]? with
  | none => rfl
  | some s =>
    simp only [Option.map_some, Option.bind_some, Struct.spec, Array.length_toList]
    by_cases less : i < s.fields.size
    · rw [ite_eq_left less, ite_eq_left less, state_structs (c := c.put vs) e]
      simp only [Struct.spec, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]; rfl
    · rw [ite_eq_right less, ite_eq_right less]

theorem right_struct_set (t : TypesOf c.frame.home) {x : Idx} {i : FieldIdx} : Right H P.choices c (.STRUCT_SET x i) (structSet c x i.toNat c.frame.vals) := by
  have only {vs z' o} (r : Redex H P.choices c.state vs (.STRUCT_SET x i) z' o) : ∃ v, (vs = [.REF_NULL_ADDR, v] ∧ z' = c.state ∧ o = [.TRAP]) ∨ ∃ a zt f, vs = [.REF_STRUCT_ADDR a, v] ∧ c.fieldAt? x i.toNat = some zt ∧
      Spec.packfield_ zt v = some f ∧ Spec.with_struct c.state a i.toNat f = some z' ∧ o = [] := by
    cases r with
    | struct_set_null => exact ⟨_, .inl ⟨rfl, rfl, rfl⟩⟩
    | struct_set_struct type len exp zt pack put => exact ⟨_, .inr ⟨_, _, _, rfl, (fieldAt_iff t).mpr ⟨_, _, _, type, len, exp, zt⟩, pack, put, rfl⟩⟩
  generalize h : c.frame.vals = vals
  rcases vals with _ | ⟨v, _ | ⟨r, vs⟩⟩
  · refine right_none fun ws vs z' o e r => ?_
    rw [h] at e
    obtain ⟨_, ⟨rfl, _⟩ | ⟨_, _, _, rfl, _⟩⟩ := only r <;> cases e
  · refine right_none fun ws vs z' o e r => ?_
    rw [h] at e
    obtain ⟨_, ⟨rfl, _⟩ | ⟨_, _, _, rfl, _⟩⟩ := only r <;> cases e
  · cases s : struct? r with
    | none =>
      have : structSet c x i.toNat (v :: r :: vs) = none := by unfold structSet; simp only [s, Option.bind_eq_bind, Option.bind_none]
      rw [this]
      refine right_none fun ws vs z' o e r' => ?_
      rw [h] at e
      obtain ⟨_, ⟨rfl, _⟩ | ⟨_, _, _, rfl, _⟩⟩ := only r' <;> cases e <;> cases s
    | some a? =>
      rcases struct?_some s with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩
      · refine right_trap (vs := [.REF_NULL_ADDR, v]) h .struct_set_null (fun ws' vs' z' o e r => ?_) (why := .nullStructure) rfl
        rw [h] at e
        obtain ⟨_, ⟨rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, _⟩⟩ := only r
        · exact ⟨rfl, rfl⟩
        · cases e
      · let c' (f : FieldVal) : Config := (c.put vs).mapStructs (·.modify a fun ⟨type, fields⟩ => ⟨type, fields.set! i.toNat f⟩)
        have step : structSet c x i.toNat (v :: .REF_STRUCT_ADDR a :: vs) = ((c.fieldAt? x i.toNat).bind (Spec.packfield_ · v)).bind fun f => (c.store.structs[a]?).bind fun s => if i.toNat < s.fields.size then some (.step (c' f)) else none := by
          unfold structSet Config.fieldAt?
          simp only [struct?, Option.bind_eq_bind, Option.bind_some]
          cases c.fields? x with
          | none => rfl
          | some fts =>
            simp only [Option.bind_some]
            cases fts[i.toNat]? with
            | none => rfl
            | some ft =>
              obtain ⟨m, zt⟩ := ft
              simp only [Option.bind_some, Option.map_some, storageOf]
              cases Spec.packfield_ zt v with
              | none => rfl
              | some f => simp only [Option.bind_some]; cases c.store.structs[a]? <;> rfl
        rw [step]
        have alike {ws vs' z' o} (e : c.frame.vals = vs'.reverse ++ ws) (r : Redex H P.choices c.state vs' (.STRUCT_SET x i) z' o) : ws = vs ∧ o = [] ∧
            ∃ f s, (c.fieldAt? x i.toNat).bind (Spec.packfield_ · v) = some f ∧ c.store.structs[a]? = some s ∧ i.toNat < s.fields.size ∧ z' = (c' f).state := by
          rw [h] at e
          obtain ⟨_, ⟨rfl, _⟩ | ⟨_, zt, f, rfl, h₁, h₂, h₃, rfl⟩⟩ := only r
          · cases e
          · cases e
            rw [with_struct_eq _ _ _ ws] at h₃
            obtain ⟨s, h₄, h₅⟩ := Option.bind_eq_some_iff.mp h₃
            split at h₅
            · next less => cases h₅; exact ⟨rfl, rfl, f, s, by rw [h₁]; exact h₂, h₄, less, rfl⟩
            · cases h₅
        cases f : (c.fieldAt? x i.toNat).bind (Spec.packfield_ · v) with
        | none =>
          refine right_none fun ws vs' z' o e r => ?_
          obtain ⟨_, _, f', _, h₁, _⟩ := alike e r
          rw [f] at h₁; cases h₁
        | some f' =>
          simp only [Option.bind_some]
          cases s' : c.store.structs[a]? with
          | none =>
            refine right_none fun ws vs' z' o e r => ?_
            obtain ⟨_, _, _, _, _, h₂, _⟩ := alike e r
            rw [s'] at h₂; cases h₂
          | some s =>
            simp only [Option.bind_some]
            by_cases less : i.toNat < s.fields.size
            · rw [ite_eq_left less]
              obtain ⟨zt, h₁, h₂⟩ := Option.bind_eq_some_iff.mp f
              obtain ⟨dt, muts, zts, type, len, exp, at_⟩ := (fieldAt_iff t).mp h₁
              refine ⟨fun ws' vs' z' o e r => ?_, fun _ _ _ => ⟨vs, [.REF_STRUCT_ADDR a, v], _, _, h, .struct_set_struct type len exp at_ h₂ (by rw [with_struct_eq _ _ _ vs, s', Option.bind_some, ite_eq_left less])⟩, fun cs h => by cases h⟩
              obtain ⟨rfl, rfl, _, _, h₃, _, _, rfl⟩ := alike e r
              cases f.symm.trans h₃
              exact ⟨_, rfl, rfl, ⟨[], [], rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
            · rw [ite_eq_right less]
              refine right_none fun ws vs' z' o e r => ?_
              obtain ⟨_, _, _, _, _, h₂, less', _⟩ := alike e r
              cases s'.symm.trans h₂; exact less less'

/-! ## Arrays, one field -/

theorem arrays_size : (Spec.s c.state).ARRAYS.length = c.store.arrays.size := by show (c.store.arrays.toList.map Arr.spec).length = _; rw [List.length_map, Array.length_toList]

theorem state_array (s : Arr) (vs : List Val) : ((c.mapArrays (·.push s)).put vs).state = Spec.add_arrayinst c.state s.spec := by
  obtain ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  simp only [Config.state, Config.mapArrays, Config.put, Spec.add_arrayinst, Spec.sof, Spec.fof, Spec.store, Spec.frame, Store.spec, Array.toList_push, List.map_append, List.map_cons, List.map_nil]; rfl

/-- The machine with another array at a place that has one. -/
theorem state_arrays {a : Nat} {s : Arr} (h : c.store.arrays[a]? = some s) (f : Arr → Arr) :
    (c.mapArrays (·.modify a f)).state = ⟨{ c.state.store with ARRAYS := c.state.store.ARRAYS.set a (f s).spec }, c.state.frame⟩ := by
  obtain ⟨⟨tags, globals, mems, tables, funcs, datas, elems, structs, arrays, exns, instances⟩, ⟨ar, lo, ho, bl, va, co⟩, ca, de⟩ := c
  obtain ⟨less, rfl⟩ := Array.getElem?_eq_some_iff.mp h
  simp only [Config.state, Config.mapArrays, Store.spec, State.mk.injEq, and_true]
  rw [modify_toList less, List.map_set]

theorem with_array_eq (a i : Nat) (f : FieldVal) (vs : List Val) : Spec.with_array c.state a i f = (c.store.arrays[a]?).bind fun s => if i < s.fields.size then some ((c.put vs).withField a i f).state else none := by
  show ((c.store.arrays.toList.map Arr.spec)[a]?).bind _ = _
  rw [List.getElem?_map, Array.getElem?_toList]
  cases e : c.store.arrays[a]? with
  | none => rfl
  | some s =>
    simp only [Option.map_some, Option.bind_some, Arr.spec, Array.length_toList]
    by_cases less : i < s.fields.size
    · rw [ite_eq_left less, ite_eq_left less, Config.withField, state_arrays (c := c.put vs) e]
      simp only [Arr.spec, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]; rfl
    · rw [ite_eq_right less, ite_eq_right less]

/-- What a new array with these fields is for the source. -/
theorem newArray_eq (x : Idx) (fields : Array FieldVal) (vs : List Val) : c.newArray x fields vs = (Spec.type c.state x).map fun dt => .step ((c.mapArrays (·.push ⟨dt, fields⟩)).put (.REF_ARRAY_ADDR c.store.arrays.size :: vs)) := by
  rw [type_eq]; unfold Config.newArray; cases c.frame.home.types[x.toNat]? <;> rfl

/-- What the rule for so many values says. -/
theorem fixed_only (t : TypesOf c.frame.home) {x : Idx} {n : uN 32} {vs : List Val} {z' : State} {o : List Instr} (r : Redex H P.choices c.state vs (.ARRAY_NEW_FIXED x n) z' o) :
    ∃ dt zt fields, Spec.type c.state x = some dt ∧ c.element? x = some zt ∧ vs.length = n.toNat ∧ vs.mapM (Spec.packfield_ zt) = some fields ∧ z' = Spec.add_arrayinst c.state ⟨dt, fields⟩ ∧ o = [.REF_ARRAY_ADDR c.store.arrays.size] := by
  cases r with
  | array_new_fixed len type exp addr pack inst =>
    subst inst addr
    exact ⟨_, _, _, type, (array_type t).mpr ⟨_, _, type, exp⟩, len, pack, rfl, by rw [arrays_size]⟩

theorem right_array_new_fixed (t : TypesOf c.frame.home) {x : Idx} {n : uN 32} : Right H P.choices c (.ARRAY_NEW_FIXED x n) (arrayNewFixed c x n.toNat c.frame.vals) := by
  cases s : split n.toNat c.frame.vals with
  | none =>
    have : arrayNewFixed c x n.toNat c.frame.vals = none := by unfold arrayNewFixed; rw [s]; rfl
    rw [this]
    refine right_none fun ws vs z' o e r => ?_
    obtain ⟨_, _, _, _, _, l, _⟩ := fixed_only t r
    have := split_iff.mpr ⟨e, show vs.reverse.length = n.toNat by rw [List.length_reverse, l]⟩
    rw [s] at this; cases this
  | some p =>
    obtain ⟨taken, below⟩ := p
    obtain ⟨e, l⟩ := split_iff.mp s
    have step : arrayNewFixed c x n.toNat c.frame.vals = ((c.element? x).bind fun zt => taken.reverse.mapM (Spec.packfield_ zt)).bind fun fields => c.newArray x fields.toArray below := by
      unfold arrayNewFixed; rw [s]
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases c.element? x <;> rfl
    rw [step]
    have alike {ws vs z' o} (e' : c.frame.vals = vs.reverse ++ ws) (r : Redex H P.choices c.state vs (.ARRAY_NEW_FIXED x n) z' o) : ws = below ∧
        ∃ dt fields, Spec.type c.state x = some dt ∧ ((c.element? x).bind fun zt => taken.reverse.mapM (Spec.packfield_ zt)) = some fields ∧ z' = Spec.add_arrayinst c.state ⟨dt, fields⟩ ∧ o = [.REF_ARRAY_ADDR c.store.arrays.size] := by
      obtain ⟨dt, zt, fields, type, elem, l', pack, rfl, rfl⟩ := fixed_only t r
      have : split n.toNat c.frame.vals = some (vs.reverse, ws) := split_iff.mpr ⟨e', by rw [List.length_reverse, l']⟩
      cases s.symm.trans this
      rw [List.reverse_reverse, elem]
      exact ⟨rfl, dt, fields, type, pack, rfl, rfl⟩
    cases f : (c.element? x).bind fun zt => taken.reverse.mapM (Spec.packfield_ zt) with
    | none =>
      refine right_none fun ws vs z' o e' r => ?_
      obtain ⟨_, _, _, _, f', _⟩ := alike e' r
      rw [f] at f'; cases f'
    | some fields =>
      obtain ⟨zt, elem, pack⟩ := Option.bind_eq_some_iff.mp f
      obtain ⟨dt, m, type, exp⟩ := (array_type t).mp elem
      simp only [Option.bind_some, newArray_eq, type, Option.map_some]
      refine ⟨fun ws' vs' z' o e' r => ?_, fun _ _ _ => ⟨below, taken.reverse, _, _, by rw [List.reverse_reverse]; exact e, .array_new_fixed (by rw [List.length_reverse]; exact l) type exp arrays_size.symm pack rfl⟩, fun cs h => by cases h⟩
      obtain ⟨rfl, dt', fields', type', f', rfl, rfl⟩ := alike e' r
      cases f.symm.trans f'
      cases type.symm.trans type'
      exact ⟨_, rfl, by rw [state_array]; rfl, ⟨[.REF_ARRAY_ADDR c.store.arrays.size], [], rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem right_array_len : Right H P.choices c .ARRAY_LEN (arrayLen c c.frame.vals) := by
  have only {vs z' o} (r : Redex H P.choices c.state vs .ARRAY_LEN z' o) : z' = c.state ∧ ((vs = [.REF_NULL_ADDR] ∧ o = [.TRAP]) ∨ ∃ a n, vs = [.REF_ARRAY_ADDR a] ∧ c.arrayLength a = some n ∧ n < reach .I32 ∧ o = [(i32 n).toInstr]) := by
    cases r with
    | array_len_null => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    | array_len_array g size =>
      obtain ⟨s, e, rfl, l⟩ := is_array g
      rw [l] at size
      refine ⟨rfl, .inr ⟨_, s.fields.size, rfl, by rw [arrayLength_eq, e]; rfl, by rw [← uN.mk?_eq_some.mp size]; exact BitVec.isLt _, ?_⟩⟩
      rw [← uN.mk?_eq_some.mp size]; simp [i32, Val.toInstr]
  generalize h : c.frame.vals = vals
  rcases vals with _ | ⟨r, vs⟩
  · refine right_none fun ws vs z' o e r => ?_
    rw [h] at e
    obtain ⟨_, ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩⟩ := only r <;> cases e
  · cases s : array? r with
    | none =>
      have : arrayLen c (r :: vs) = none := by unfold arrayLen; simp only [s, Option.bind_eq_bind, Option.bind_none]
      rw [this]
      refine right_none fun ws vs z' o e r' => ?_
      rw [h] at e
      obtain ⟨_, ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩⟩ := only r' <;> cases e <;> cases s
    | some a? =>
      rcases array?_some s with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩
      · refine right_trap (vs := [.REF_NULL_ADDR]) h .array_len_null (fun ws' vs' z' o e r => ?_) (why := .nullArray) rfl
        rw [h] at e
        obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨_, _, rfl, _⟩⟩ := only r
        · exact ⟨rfl, rfl⟩
        · cases e
      · have step : arrayLen c (.REF_ARRAY_ADDR a :: vs) = ((c.arrayLength a).bind fun n => if n < reach .I32 then some (i32 n) else none).map fun v => .step (c.put (v :: vs)) := by
          unfold arrayLen
          simp only [array?, Option.bind_eq_bind, Option.bind_some]
          cases c.arrayLength a with
          | none => rfl
          | some n => simp only [Option.bind_some]; split <;> rfl
        rw [step]
        refine right_value (vs := [.REF_ARRAY_ADDR a]) (below := vs) h _ (fun ws' vs' z' o e r => ?_) fun v got => ?_
        · rw [h] at e
          obtain ⟨rfl, ⟨rfl, _⟩ | ⟨_, n, rfl, h₁, h₂, rfl⟩⟩ := only r
          · cases e
          · cases e; exact ⟨rfl, rfl, _, by rw [h₁, Option.bind_some, ite_eq_left h₂], rfl⟩
        · obtain ⟨n, h₁, got⟩ := Option.bind_eq_some_iff.mp got
          split at got <;> cases got
          next less =>
          obtain ⟨s, e, rfl⟩ := Option.map_eq_some_iff.mp h₁
          exact .array_len_array (by rw [arrays_eq, e]; rfl) (by rw [show (Arr.spec s).FIELDS.length = s.fields.size from Array.length_toList]; exact mk_some less)

/-- An index on an array or null, in front of other values. -/
theorem right_array_get (t : TypesOf c.frame.home) {sx? : Option Sx} {x : Idx} : Right H P.choices c (.ARRAY_GET sx? x) (arrayGet c sx? x c.frame.vals) := by
  have only {vs z' o} (r : Redex H P.choices c.state vs (.ARRAY_GET sx? x) z' o) : ∃ i : Num_ .I32, z' = c.state ∧ ((vs = [.REF_NULL_ADDR, .CONST .I32 i] ∧ o = [.TRAP]) ∨ ∃ a s, vs = [.REF_ARRAY_ADDR a, .CONST .I32 i] ∧ c.store.arrays[a]? = some s ∧
      ((s.fields[i.toNat]? = none ∧ o = [.TRAP]) ∨ ∃ zt f v, c.element? x = some zt ∧ s.fields[i.toNat]? = some f ∧ Spec.unpackfield_ zt sx? f = some v ∧ o = [v.toInstr])) := by
    cases r with
    | array_get_null => exact ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
    | array_get_oob g over =>
      obtain ⟨s, e, rfl, l⟩ := is_array g
      rw [l] at over
      exact ⟨_, rfl, .inr ⟨_, s, rfl, e, .inl ⟨Array.getElem?_eq_none over, rfl⟩⟩⟩
    | array_get_array type exp g field unpack =>
      obtain ⟨s, e, rfl, l⟩ := is_array g
      exact ⟨_, rfl, .inr ⟨_, s, rfl, e, .inr ⟨_, _, _, (array_type t).mpr ⟨_, _, type, exp⟩, by rw [← Array.getElem?_toList]; exact field, unpack, rfl⟩⟩⟩
  generalize h : c.frame.vals = vals
  by_cases shape : ∃ (i : Num_ .I32) (r : Val) (vs : List Val) (a? : Option Nat), vals = .CONST .I32 i :: r :: vs ∧ array? r = some a?
  · obtain ⟨i, r, vs, a?, rfl, s⟩ := shape
    rcases array?_some s with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩
    · refine right_trap (vs := [.REF_NULL_ADDR, .CONST .I32 i]) h .array_get_null (fun ws' vs' z' o e r => ?_) (why := .nullArray) rfl
      rw [h] at e
      obtain ⟨_, rfl, ⟨rfl, rfl⟩ | ⟨_, _, rfl, _⟩⟩ := only r
      · exact ⟨rfl, rfl⟩
      · cases e
    · have step : arrayGet c sx? x (.CONST .I32 i :: .REF_ARRAY_ADDR a :: vs) = (c.store.arrays[a]?).bind fun s => match s.fields[i.toNat]? with
          | some f => ((c.element? x).bind fun zt => Spec.unpackfield_ zt sx? f).map fun v => .step (c.put (v :: vs))
          | none => c.trap .arrayBounds := by
        unfold arrayGet
        simp only [int?, array?, Option.bind_eq_bind, Option.bind_some]
        cases c.store.arrays[a]? with
        | none => rfl
        | some s =>
          simp only [Option.bind_some]
          cases s.fields[i.toNat]? with
          | none => rfl
          | some f =>
            cases c.element? x with
            | none => rfl
            | some zt => simp only [Option.bind_some]; cases Spec.unpackfield_ zt sx? f <;> rfl
      rw [step]
      have alike {ws vs' z' o} (e : c.frame.vals = vs'.reverse ++ ws) (r : Redex H P.choices c.state vs' (.ARRAY_GET sx? x) z' o) : ws = vs ∧ z' = c.state ∧ ∃ s, c.store.arrays[a]? = some s ∧
          ((s.fields[i.toNat]? = none ∧ o = [.TRAP]) ∨ ∃ zt f v, c.element? x = some zt ∧ s.fields[i.toNat]? = some f ∧ Spec.unpackfield_ zt sx? f = some v ∧ o = [v.toInstr]) := by
        rw [h] at e
        obtain ⟨_, rfl, ⟨rfl, _⟩ | ⟨_, s, rfl, h₁, h₂⟩⟩ := only r
        · cases e
        · cases e; exact ⟨rfl, rfl, s, h₁, h₂⟩
      cases s' : c.store.arrays[a]? with
      | none =>
        refine right_none fun ws vs' z' o e r => ?_
        obtain ⟨_, _, _, h₁, _⟩ := alike e r
        rw [s'] at h₁; cases h₁
      | some s =>
        have g : (Spec.s c.state).ARRAYS[a]? = some s.spec := by rw [arrays_eq, s']; rfl
        simp only [Option.bind_some]
        cases f : s.fields[i.toNat]? with
        | none =>
          refine right_trap (vs := [.REF_ARRAY_ADDR a, .CONST .I32 i]) h (.array_get_oob g (by rw [show (Arr.spec s).FIELDS.length = s.fields.size from Array.length_toList]; exact Array.getElem?_eq_none_iff.mp f)) (fun ws' vs' z' o e r => ?_) rfl
          obtain ⟨_, rfl, _, h₁, ⟨_, rfl⟩ | ⟨_, _, _, _, h₂, _⟩⟩ := alike e r
          · exact ⟨rfl, rfl⟩
          · cases s'.symm.trans h₁; rw [f] at h₂; cases h₂
        | some f' =>
          refine right_value (vs := [.REF_ARRAY_ADDR a, .CONST .I32 i]) (below := vs) h _ (fun ws' vs' z' o e r => ?_) fun v got => ?_
          · obtain ⟨rfl, rfl, _, h₁, ⟨h₂, _⟩ | ⟨zt, _, v, h₂, h₃, h₄, rfl⟩⟩ := alike e r
            · cases s'.symm.trans h₁; rw [f] at h₂; cases h₂
            · cases s'.symm.trans h₁; cases f.symm.trans h₃; exact ⟨rfl, rfl, v, by rw [h₂]; exact h₄, rfl⟩
          · obtain ⟨zt, h₁, h₂⟩ := Option.bind_eq_some_iff.mp got
            obtain ⟨dt, m, type, exp⟩ := (array_type t).mp h₁
            exact .array_get_array type exp g (by show s.fields.toList[i.toNat]? = _; rw [Array.getElem?_toList]; exact f) h₂
  · have : arrayGet c sx? x vals = none := by
      unfold arrayGet
      rcases vals with _ | ⟨n, _ | ⟨r, vs⟩⟩
      · rfl
      · rfl
      · cases n' : int? n with
        | none => simp only [n', Option.bind_eq_bind, Option.bind_none]
        | some n'' =>
          obtain ⟨i, rfl, _⟩ := int?_some n'
          cases s : array? r with
          | none => simp only [n', s, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
          | some a? => exact (shape ⟨i, r, vs, a?, rfl, s⟩).elim
    rw [this]
    refine right_none fun ws vs z' o e r => ?_
    rw [h] at e
    obtain ⟨i, _, ⟨rfl, _⟩ | ⟨a, _, rfl, _⟩⟩ := only r
    · exact shape ⟨i, .REF_NULL_ADDR, ws, none, e, rfl⟩
    · exact shape ⟨i, .REF_ARRAY_ADDR a, ws, some a, e, rfl⟩

theorem right_array_set (t : TypesOf c.frame.home) {x : Idx} : Right H P.choices c (.ARRAY_SET x) (arraySet c x c.frame.vals) := by
  have only {vs z' o} (r : Redex H P.choices c.state vs (.ARRAY_SET x) z' o) : ∃ (i : Num_ .I32) (v : Val), (vs = [.REF_NULL_ADDR, .CONST .I32 i, v] ∧ z' = c.state ∧ o = [.TRAP]) ∨ ∃ a s, vs = [.REF_ARRAY_ADDR a, .CONST .I32 i, v] ∧ c.store.arrays[a]? = some s ∧
      ((s.fields.size ≤ i.toNat ∧ z' = c.state ∧ o = [.TRAP]) ∨ i.toNat < s.fields.size ∧ ∃ zt f, c.element? x = some zt ∧ Spec.packfield_ zt v = some f ∧ Spec.with_array c.state a i.toNat f = some z' ∧ o = []) := by
    cases r with
    | array_set_null => exact ⟨_, _, .inl ⟨rfl, rfl, rfl⟩⟩
    | array_set_oob g over =>
      obtain ⟨s, e, rfl, l⟩ := is_array g
      rw [l] at over
      exact ⟨_, _, .inr ⟨_, s, rfl, e, .inl ⟨over, rfl, rfl⟩⟩⟩
    | array_set_array type exp pack put =>
      have put' := put
      rw [with_array_eq _ _ _ []] at put'
      obtain ⟨s, e, put'⟩ := Option.bind_eq_some_iff.mp put'
      split at put'
      · next less => exact ⟨_, _, .inr ⟨_, s, rfl, e, .inr ⟨less, _, _, (array_type t).mpr ⟨_, _, type, exp⟩, pack, put, rfl⟩⟩⟩
      · cases put'
  generalize h : c.frame.vals = vals
  by_cases shape : ∃ (v : Val) (i : Num_ .I32) (r : Val) (vs : List Val) (a? : Option Nat), vals = v :: .CONST .I32 i :: r :: vs ∧ array? r = some a?
  · obtain ⟨v, i, r, vs, a?, rfl, s⟩ := shape
    rcases array?_some s with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩
    · refine right_trap (vs := [.REF_NULL_ADDR, .CONST .I32 i, v]) h .array_set_null (fun ws' vs' z' o e r => ?_) (why := .nullArray) rfl
      rw [h] at e
      obtain ⟨_, _, ⟨rfl, rfl, rfl⟩ | ⟨_, _, rfl, _⟩⟩ := only r
      · exact ⟨rfl, rfl⟩
      · cases e
    · have step : arraySet c x (v :: .CONST .I32 i :: .REF_ARRAY_ADDR a :: vs) = (c.store.arrays[a]?).bind fun s => if i.toNat < s.fields.size then
          ((c.element? x).bind (Spec.packfield_ · v)).map fun f => .step ((c.put vs).withField a i.toNat f) else c.trap .arrayBounds := by
        unfold arraySet
        simp only [int?, array?, Option.bind_eq_bind, Option.bind_some, arrayLength_eq]
        cases c.store.arrays[a]? with
        | none => rfl
        | some s =>
          simp only [Option.bind_some, Option.map_some]
          split
          · cases c.element? x with
            | none => rfl
            | some zt => simp only [Option.bind_some]; cases Spec.packfield_ zt v <;> rfl
          · rfl
      rw [step]
      have alike {ws vs' z' o} (e : c.frame.vals = vs'.reverse ++ ws) (r : Redex H P.choices c.state vs' (.ARRAY_SET x) z' o) : ws = vs ∧ ∃ s, c.store.arrays[a]? = some s ∧
          ((s.fields.size ≤ i.toNat ∧ z' = c.state ∧ o = [.TRAP]) ∨ i.toNat < s.fields.size ∧ ∃ f, (c.element? x).bind (Spec.packfield_ · v) = some f ∧ z' = ((c.put vs).withField a i.toNat f).state ∧ o = []) := by
        rw [h] at e
        obtain ⟨_, _, ⟨rfl, _⟩ | ⟨_, s, rfl, h₁, h₂⟩⟩ := only r
        · cases e
        · cases e
          refine ⟨rfl, s, h₁, ?_⟩
          rcases h₂ with h₂ | ⟨less, zt, f, h₃, h₄, h₅, rfl⟩
          · exact .inl h₂
          · rw [with_array_eq _ _ _ ws, h₁, Option.bind_some, ite_eq_left less] at h₅
            exact .inr ⟨less, f, by rw [h₃]; exact h₄, (Option.some.inj h₅).symm, rfl⟩
      cases s' : c.store.arrays[a]? with
      | none =>
        refine right_none fun ws vs' z' o e r => ?_
        obtain ⟨_, _, h₁, _⟩ := alike e r
        rw [s'] at h₁; cases h₁
      | some s =>
        have g : (Spec.s c.state).ARRAYS[a]? = some s.spec := by rw [arrays_eq, s']; rfl
        simp only [Option.bind_some]
        by_cases less : i.toNat < s.fields.size
        · rw [ite_eq_left less]
          cases f : (c.element? x).bind (Spec.packfield_ · v) with
          | none =>
            refine right_none fun ws vs' z' o e r => ?_
            obtain ⟨_, _, h₁, ⟨over, _⟩ | ⟨_, _, h₂, _⟩⟩ := alike e r
            · cases s'.symm.trans h₁; omega
            · rw [f] at h₂; cases h₂
          | some f' =>
            obtain ⟨zt, h₁, h₂⟩ := Option.bind_eq_some_iff.mp f
            obtain ⟨dt, m, type, exp⟩ := (array_type t).mp h₁
            refine ⟨fun ws' vs' z' o e r => ?_, fun _ _ _ => ⟨vs, [.REF_ARRAY_ADDR a, .CONST .I32 i, v], _, _, h, .array_set_array type exp h₂ (by rw [with_array_eq _ _ _ vs, s', Option.bind_some, ite_eq_left less])⟩, fun cs h => by cases h⟩
            obtain ⟨rfl, _, h₃, ⟨over, _⟩ | ⟨_, _, h₄, rfl, rfl⟩⟩ := alike e r
            · cases s'.symm.trans h₃; omega
            · cases f.symm.trans h₄; exact ⟨_, rfl, rfl, ⟨[], [], rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
        · rw [ite_eq_right less]
          refine right_trap (vs := [.REF_ARRAY_ADDR a, .CONST .I32 i, v]) h (.array_set_oob g (by rw [show (Arr.spec s).FIELDS.length = s.fields.size from Array.length_toList]; exact Nat.le_of_not_lt less)) (fun ws' vs' z' o e r => ?_) rfl
          obtain ⟨_, _, h₁, ⟨_, rfl, rfl⟩ | ⟨less', _⟩⟩ := alike e r
          · exact ⟨rfl, rfl⟩
          · cases s'.symm.trans h₁; exact (less less').elim
  · have : arraySet c x vals = none := by
      unfold arraySet
      rcases vals with _ | ⟨v, _ | ⟨n, _ | ⟨r, vs⟩⟩⟩
      · rfl
      · rfl
      · rfl
      · cases n' : int? n with
        | none => simp only [n', Option.bind_eq_bind, Option.bind_none]
        | some n'' =>
          obtain ⟨i, rfl, _⟩ := int?_some n'
          cases s : array? r with
          | none => simp only [n', s, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
          | some a? => exact (shape ⟨v, i, r, vs, a?, rfl, s⟩).elim
    rw [this]
    refine right_none fun ws vs z' o e r => ?_
    rw [h] at e
    obtain ⟨i, v, ⟨rfl, _⟩ | ⟨a, _, rfl, _⟩⟩ := only r
    · exact shape ⟨v, i, .REF_NULL_ADDR, ws, none, e, rfl⟩
    · exact shape ⟨v, i, .REF_ARRAY_ADDR a, ws, some a, e, rfl⟩

end Wasm.Machine
