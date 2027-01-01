import Wasm.Validation.Stacks

/-!
# The context of the rules and that of the algorithm

The rules look types up as they were written, and validation has them closed, with the parameters and results of functions and tags beside them. `Stands` says that the one context stands for the other. What is looked
up in the one is then the closure of what is looked up in the other (spec 016 FR16).
-/

namespace Wasm.Validation

open Types

variable {C : Wasm.Context} {cs : List DefType}

/-- A heap type that is valid, and that matching can be asked about. -/
def GoodHeap (C : Wasm.Context) (ht : HeapType) : Prop := Spec.Heaptype_ok C ht ∧ Fit C ht

abbrev Good (C : Wasm.Context) (t : ValType) : Prop := t.Every (GoodHeap C)

abbrev close (cs : List DefType) (t : ValType) : ValType := t.subst (closing cs)

theorem Good.ok {t : ValType} (h : Good C t) : Spec.Valtype_ok C t := valtype_of_every (h.imp fun _ => And.left)

theorem Good.fit {t : ValType} (h : Good C t) : FitVal C t := by
  cases t with
  | REF n ht => exact And.right h
  | _ => trivial

theorem Good.closed (r : Ready C cs) {t : ValType} (h : Good C t) : ClosedVal C cs (close cs t) := (val_closed r h.ok h.fit).1

theorem Good.to (r : Ready C cs) {t : ValType} (h : Good C t) : Spec.Valtype_sub C t (close cs t) := (val_closed r h.ok h.fit).2.1

theorem Good.from (r : Ready C cs) {t : ValType} (h : Good C t) : Spec.Valtype_sub C (close cs t) t := (val_closed r h.ok h.fit).2.2

/-- The same of each type in a list. -/
theorem goodAll (r : Ready C cs) : {ts : List ValType} → (∀ t ∈ ts, Good C t) →
    OkAll C ts ∧ ClosedAll C cs (ts.map (close cs)) ∧ Spec.Resulttype_sub C ts (ts.map (close cs)) ∧ Spec.Resulttype_sub C (ts.map (close cs)) ts
  | [], _ => ⟨okAll_nil, closedAll_nil, subs_nil, subs_nil⟩
  | t :: ts, h => by
    have g := h t (by simp)
    obtain ⟨a, b, c, d⟩ := goodAll r fun t m => h t (List.mem_cons_of_mem _ m)
    refine ⟨fun t m => (h t m).ok, fun t' m => ?_, subs_cons.mpr ⟨g.to r, c⟩, subs_cons.mpr ⟨g.from r, d⟩⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact g.closed r
    · exact b t' m

/-- A field is not of the type `BOT`, which is for validation alone. -/
def _root_.Wasm.FieldType.NoBot : FieldType → Prop
  | .mk _ zt => zt ≠ .BOT

/-- No field of a structure or of an array is of the type `BOT`. -/
def NoBottom : CompType → Prop
  | .STRUCT fts => ∀ ft ∈ fts, ft.NoBot
  | .ARRAY ft => ft.NoBot
  | .FUNC _ _ => True

/-- The functions of a type, if it is one of functions. -/
structure Parts (C : Wasm.Context) (cs : List DefType) (d : DefType) (ts us : List ValType) : Prop where
  expand : Spec.Expand d (.FUNC ts us)
  params : ∀ t ∈ ts, Good C t
  results : ∀ t ∈ us, Good C t

/-- The context of the rules, and the one that validation has for it. -/
structure Stands (C : Wasm.Context) (cs : List DefType) (K : Context) : Prop where
  ready : Ready C cs
  types : K.types = cs.toArray
  shapesSize : K.shapes.size = C.TYPES.length
  shapes : ∀ (x : Nat) (d : DefType), C.TYPES[x]? = some d → ∃ ct, Spec.Expand d ct ∧ ct.Every (GoodHeap C) ∧ NoBottom ct ∧ K.shapes[x]? = some (ct.subst (closing cs))
  tagsSize : K.tags.size = C.TAGS.length
  tags : ∀ (x : Nat) (tu : TagType), C.TAGS[x]? = some tu → ∃ d ts, Spec.as_deftype tu = some d ∧ Spec.Expand d (.FUNC ts []) ∧ (∀ t ∈ ts, Good C t) ∧ K.tags[x]? = some (ts.map (close cs))
  globals : K.globals = (C.GLOBALS.map fun gt => (⟨gt.mut?, close cs gt.valtype⟩ : GlobalType)).toArray
  goodGlobals : ∀ gt ∈ C.GLOBALS, Good C gt.valtype
  mems : K.mems = C.MEMS.toArray
  tables : K.tables = (C.TABLES.map fun tt => (⟨tt.addrtype, tt.limits, ⟨tt.reftype.null?, tt.reftype.heaptype.subst (closing cs)⟩⟩ : TableType)).toArray
  goodTables : ∀ tt ∈ C.TABLES, GoodHeap C tt.reftype.heaptype
  funcsSize : K.funcs.size = C.FUNCS.length
  funcs : ∀ (x : Nat) (d : DefType), C.FUNCS[x]? = some d → GoodHeap C d.toHeapType ∧ ∃ ts us, Spec.Expand d (.FUNC ts us) ∧ (∀ t ∈ ts, Good C t) ∧ (∀ t ∈ us, Good C t) ∧
    K.funcs[x]? = some (d.subst (closing cs), ts.map (close cs), us.map (close cs))
  datas : K.datas = C.DATAS.length
  elems : K.elems = (C.ELEMS.map fun rt => (⟨rt.null?, rt.heaptype.subst (closing cs)⟩ : RefType)).toArray
  goodElems : ∀ rt ∈ C.ELEMS, GoodHeap C rt.heaptype
  refs : ∀ x : Idx, K.refs.contains x.toNat = true ↔ x ∈ C.REFS
  locals : K.locals = (C.LOCALS.map fun lt => close cs lt.valtype).toArray
  goodLocals : ∀ lt ∈ C.LOCALS, Good C lt.valtype
  labels : K.labels = C.LABELS.map (·.map (close cs))
  goodLabels : ∀ ts ∈ C.LABELS, ∀ t ∈ ts, Good C t
  catches : K.catches = C.CATCHES
  results : K.results = C.RETURN.map (·.map (close cs))
  goodResults : ∀ ts ∈ C.RETURN, ∀ t ∈ ts, Good C t

/-! ## Looking up -/

theorem look_ok {α : Type} {what : String} {xs : Array α} {x : Idx} {a : α} : look what xs x = .ok a ↔ xs[x.toNat]? = some a := by
  unfold look; cases xs[x.toNat]? <;> simp

theorem expand_unique {d : DefType} {a b : CompType} (h : Spec.Expand d a) (k : Spec.Expand d b) : a = b := by
  cases h with | mk h => cases k with | mk k => cases h.symm.trans k; rfl

variable {K : Context}

theorem Stands.shape (s : Stands C cs K) {x : Idx} {ct : CompType} {what : String} : look what K.shapes x = .ok ct ↔
    ∃ d ct₀, C.TYPES[x.toNat]? = some d ∧ Spec.Expand d ct₀ ∧ (ct₀.Every (GoodHeap C) ∧ NoBottom ct₀) ∧ ct = ct₀.subst (closing cs) := by
  rw [look_ok]
  constructor
  · intro h
    have l : x.toNat < C.TYPES.length := s.shapesSize ▸ (Array.getElem?_eq_some_iff.mp h).1
    obtain ⟨ct₀, e, g, n, h'⟩ := s.shapes _ _ (List.getElem?_eq_getElem l)
    exact ⟨_, ct₀, List.getElem?_eq_getElem l, e, ⟨g, n⟩, Option.some.inj (h.symm.trans h')⟩
  · rintro ⟨d, ct₀, t, e, _, rfl⟩
    obtain ⟨ct₁, e', _, _, h⟩ := s.shapes _ d t
    cases expand_unique e e'; exact h

theorem Stands.type (s : Stands C cs K) {x : Idx} {d' : DefType} {what : String} : look what K.types x = .ok d' ↔ ∃ d, C.TYPES[x.toNat]? = some d ∧ d' = d.subst (closing cs) := by
  rw [look_ok, s.types, List.getElem?_toArray]
  constructor
  · intro h
    have h' := h
    rw [s.ready.closed.each, List.getElem?_map] at h'
    obtain ⟨d, t, e⟩ := Option.map_eq_some_iff.mp h'
    exact ⟨d, t, e.symm⟩
  · rintro ⟨d, t, rfl⟩; exact s.ready.closed.index t

theorem functype_ok (s : Stands C cs K) {x : Idx} {ts' us' : List ValType} : functype K x = .ok (ts', us') ↔
    ∃ d ts us, C.TYPES[x.toNat]? = some d ∧ Parts C cs d ts us ∧ ts' = ts.map (close cs) ∧ us' = us.map (close cs) := by
  constructor
  · intro h
    unfold functype at h
    cases e : look "type" K.shapes x with
    | error _ => rw [e] at h; cases h
    | ok ct =>
      rw [e] at h
      obtain ⟨d, ct₀, t, ex, g, rfl⟩ := s.shape.mp e
      cases ct₀ with
      | FUNC ts us =>
        have h : (Except.ok (valuesSubst ts (closing cs), valuesSubst us (closing cs)) : V _) = .ok (ts', us') := h
        rw [valuesSubst_eq, valuesSubst_eq] at h
        cases h
        exact ⟨d, ts, us, t, ⟨ex, g.1.1, g.1.2⟩, rfl, rfl⟩
      | _ => cases h
  · rintro ⟨d, ts, us, t, p, rfl, rfl⟩
    have e : look "type" K.shapes x = .ok ((CompType.FUNC ts us).subst (closing cs)) := s.shape.mpr ⟨d, _, t, p.expand, ⟨⟨p.params, p.results⟩, trivial⟩, rfl⟩
    unfold functype
    rw [e]
    show (Except.ok (valuesSubst ts (closing cs), valuesSubst us (closing cs)) : V _) = _
    rw [valuesSubst_eq, valuesSubst_eq]

abbrev closeField (cs : List DefType) (ft : FieldType) : FieldType := ft.subst (closing cs)

theorem structtype_ok (s : Stands C cs K) {x : Idx} {fts' : List FieldType} : structtype K x = .ok fts' ↔
    ∃ d fts, C.TYPES[x.toNat]? = some d ∧ Spec.Expand d (.STRUCT fts) ∧ (∀ ft ∈ fts, ft.Every (GoodHeap C) ∧ ft.NoBot) ∧ fts' = fts.map (closeField cs) := by
  constructor
  · intro h
    unfold structtype at h
    cases e : look "type" K.shapes x with
    | error _ => rw [e] at h; cases h
    | ok ct =>
      rw [e] at h
      obtain ⟨d, ct₀, t, ex, g, rfl⟩ := s.shape.mp e
      cases ct₀ with
      | STRUCT fts =>
        have h : (Except.ok (fieldsSubst fts (closing cs)) : V _) = .ok fts' := h
        rw [fieldsSubst_eq] at h
        cases h
        exact ⟨d, fts, t, ex, fun ft m => ⟨g.1 ft m, g.2 ft m⟩, rfl⟩
      | _ => cases h
  · rintro ⟨d, fts, t, ex, g, rfl⟩
    have e : look "type" K.shapes x = .ok ((CompType.STRUCT fts).subst (closing cs)) := s.shape.mpr ⟨d, _, t, ex, ⟨fun ft m => (g ft m).1, fun ft m => (g ft m).2⟩, rfl⟩
    unfold structtype
    rw [e]
    show (Except.ok (fieldsSubst fts (closing cs)) : V _) = _
    rw [fieldsSubst_eq]

theorem arraytype_ok (s : Stands C cs K) {x : Idx} {ft' : FieldType} : arraytype K x = .ok ft' ↔
    ∃ d ft, C.TYPES[x.toNat]? = some d ∧ Spec.Expand d (.ARRAY ft) ∧ (ft.Every (GoodHeap C) ∧ ft.NoBot) ∧ ft' = closeField cs ft := by
  constructor
  · intro h
    unfold arraytype at h
    cases e : look "type" K.shapes x with
    | error _ => rw [e] at h; cases h
    | ok ct =>
      rw [e] at h
      obtain ⟨d, ct₀, t, ex, g, rfl⟩ := s.shape.mp e
      cases ct₀ with
      | ARRAY ft => cases h; exact ⟨d, ft, t, ex, g, rfl⟩
      | _ => cases h
  · rintro ⟨d, ft, t, ex, g, rfl⟩
    have e : look "type" K.shapes x = .ok ((CompType.ARRAY ft).subst (closing cs)) := s.shape.mpr ⟨d, _, t, ex, g, rfl⟩
    unfold arraytype
    rw [e]; rfl

/-- An index that the context has is a good heap type. -/
theorem good_index (r : Ready C cs) {x : TypeIdx} {d : DefType} (t : C.TYPES[x.toNat]? = some d) : GoodHeap C (.IDX x) :=
  ⟨.typeuse (typeuse := .IDX x) (.typeidx t), fit_index t (r.fit _ _ t)⟩

theorem refTo_ok (s : Stands C cs K) {x : Idx} {n : Option Null} {t' : ValType} : refTo K x n = .ok t' ↔ (∃ d, C.TYPES[x.toNat]? = some d) ∧ t' = close cs (.REF n (.IDX x)) := by
  have at_ {d : DefType} (t : C.TYPES[x.toNat]? = some d) : close cs (.REF n (.IDX x)) = .REF n (d.subst (closing cs)).toHeapType := by
    simp only [close, ValType.subst, HeapType.subst, closing_index s.ready.closed t, use_heap]
  constructor
  · intro h
    unfold refTo at h
    cases e : look "type" K.types x with
    | error _ => rw [e] at h; cases h
    | ok d' =>
      rw [e] at h
      obtain ⟨d, t, rfl⟩ := s.type.mp e
      cases h
      exact ⟨⟨d, t⟩, (at_ t).symm⟩
  · rintro ⟨⟨d, t⟩, rfl⟩
    unfold refTo
    rw [s.type.mpr ⟨d, t, rfl⟩, at_ t]; rfl

/-! ## Types that are written -/

/-- What a heap type of a module can be: abstract and not `BOT`, or an index. -/
def WrittenHeap (ht : HeapType) : Prop := SyntaxOnly ht ∧ ht ≠ .BOT

/-- A value type of a module. -/
def WrittenVal (t : ValType) : Prop := t.Every WrittenHeap ∧ t ≠ .BOT

theorem good_written (r : Ready C cs) {ht : HeapType} (w : SyntaxOnly ht) (ok : Spec.Heaptype_ok C ht) : GoodHeap C ht := ⟨ok, fit_written r.fit w ok⟩

theorem heaptype_eq (s : Stands C cs K) {ht ht' : HeapType} (w : SyntaxOnly ht) : heaptype K ht = .ok ht' ↔ Spec.Heaptype_ok C ht ∧ ht' = ht.subst (closing cs) := by
  have all (ok : Spec.Heaptype_ok C ht) : heaptype K ht = .ok (ht.subst (closing cs)) := by
    unfold heaptype
    rw [s.types, closeHeap_eq s.ready.closed.small (fit_written s.ready.fit w ok).known s.ready.closed]
  constructor
  · intro h
    have ok : Spec.Heaptype_ok C ht := by
      rcases w with a | ⟨y, rfl⟩
      · exact abstract_ok a
      · unfold heaptype at h
        cases t : C.TYPES[y.toNat]? with
        | some d => exact .typeuse (typeuse := .IDX y) (.typeidx t)
        | none => simp [closeHeap, s.types, s.ready.closed.unknown t] at h
    exact ⟨ok, Except.ok.inj ((all ok).symm.trans h) |>.symm⟩
  · rintro ⟨ok, rfl⟩; exact all ok

theorem reftype_eq (s : Stands C cs K) {rt rt' : RefType} (w : SyntaxOnly rt.heaptype) : reftype K rt = .ok rt' ↔ Spec.Reftype_ok C rt ∧ rt' = .REF rt.null? (rt.heaptype.subst (closing cs)) := by
  obtain ⟨n, ht⟩ := rt
  constructor
  · intro h
    unfold reftype at h
    cases e : heaptype K ht with
    | error _ => simp only [e] at h; cases h
    | ok ht' =>
      simp only [e] at h
      obtain ⟨ok, rfl⟩ := (heaptype_eq s w).mp e
      cases h; exact ⟨.mk ok, rfl⟩
  · rintro ⟨ok, rfl⟩
    have ok : Spec.Heaptype_ok C ht := by cases ok with | mk ok => exact ok
    unfold reftype
    simp only [(heaptype_eq s w).mpr ⟨ok, rfl⟩]; rfl

theorem valtype_eq (s : Stands C cs K) {t t' : ValType} (w : t.Every SyntaxOnly) : valtype K t = .ok t' ↔ Spec.Valtype_ok C t ∧ t' = close cs t := by
  cases t with
  | REF n ht =>
    rw [ref_ok]
    constructor
    · intro h
      unfold valtype at h
      cases e : heaptype K ht with
      | error _ => simp only [e] at h; cases h
      | ok ht' =>
        simp only [e] at h
        obtain ⟨ok, rfl⟩ := (heaptype_eq s w).mp e
        cases h; exact ⟨ok, rfl⟩
    · rintro ⟨ok, rfl⟩
      unfold valtype
      simp only [(heaptype_eq s w).mpr ⟨ok, rfl⟩]; rfl
  | _ => exact ⟨fun h => ⟨valtype_of_every trivial, (Except.ok.inj h).symm⟩, fun h => by rw [h.2]; rfl⟩

/-- A written type that is valid is a good one. -/
theorem goodVal_written (r : Ready C cs) {t : ValType} (w : t.Every SyntaxOnly) (ok : Spec.Valtype_ok C t) : Good C t := ((valtype_every ok).and w).imp fun _ h => good_written r h.2 h.1

/-! ## Lookups of the other kinds -/

theorem Stands.table (s : Stands C cs K) {x : Idx} {tt' : TableType} {what : String} : look what K.tables x = .ok tt' ↔
    ∃ at_ lim n ht, C.TABLES[x.toNat]? = some ⟨at_, lim, ⟨n, ht⟩⟩ ∧ GoodHeap C ht ∧ tt' = ⟨at_, lim, ⟨n, ht.subst (closing cs)⟩⟩ := by
  rw [look_ok, s.tables, List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨at_, lim, ⟨n, ht⟩⟩, e, rfl⟩; exact ⟨_, _, _, _, e, s.goodTables _ (List.mem_of_getElem? e), rfl⟩
  · rintro ⟨_, _, _, _, e, _, rfl⟩; exact ⟨_, e, rfl⟩

theorem Stands.global_ (s : Stands C cs K) {x : Idx} {gt' : GlobalType} {what : String} : look what K.globals x = .ok gt' ↔
    ∃ m t, C.GLOBALS[x.toNat]? = some ⟨m, t⟩ ∧ Good C t ∧ gt' = ⟨m, close cs t⟩ := by
  rw [look_ok, s.globals, List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨m, t⟩, e, rfl⟩; exact ⟨_, _, e, s.goodGlobals _ (List.mem_of_getElem? e), rfl⟩
  · rintro ⟨_, _, e, _, rfl⟩; exact ⟨_, e, rfl⟩

theorem Stands.mem (s : Stands C cs K) {x : Idx} {mt : MemType} {what : String} : look what K.mems x = .ok mt ↔ C.MEMS[x.toNat]? = some mt := by
  rw [look_ok, s.mems, List.getElem?_toArray]

theorem Stands.elem (s : Stands C cs K) {x : Idx} {rt' : RefType} {what : String} : look what K.elems x = .ok rt' ↔
    ∃ n ht, C.ELEMS[x.toNat]? = some ⟨n, ht⟩ ∧ GoodHeap C ht ∧ rt' = ⟨n, ht.subst (closing cs)⟩ := by
  rw [look_ok, s.elems, List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨n, ht⟩, e, rfl⟩; exact ⟨_, _, e, s.goodElems _ (List.mem_of_getElem? e), rfl⟩
  · rintro ⟨_, _, e, _, rfl⟩; exact ⟨_, e, rfl⟩

theorem Stands.func (s : Stands C cs K) {x : Idx} {d' : DefType} {ts' us' : List ValType} {what : String} : look what K.funcs x = .ok (d', ts', us') ↔
    ∃ d ts us, C.FUNCS[x.toNat]? = some d ∧ GoodHeap C d.toHeapType ∧ Parts C cs d ts us ∧ d' = d.subst (closing cs) ∧ ts' = ts.map (close cs) ∧ us' = us.map (close cs) := by
  rw [look_ok]
  constructor
  · intro h
    have l : x.toNat < C.FUNCS.length := s.funcsSize ▸ (Array.getElem?_eq_some_iff.mp h).1
    obtain ⟨g, ts, us, e, p, q, h'⟩ := s.funcs _ _ (List.getElem?_eq_getElem l)
    cases h.symm.trans h'
    exact ⟨_, ts, us, List.getElem?_eq_getElem l, g, ⟨e, p, q⟩, rfl, rfl, rfl⟩
  · rintro ⟨d, ts, us, t, _, p, rfl, rfl, rfl⟩
    obtain ⟨_, ts₁, us₁, e, _, _, h⟩ := s.funcs _ d t
    cases expand_unique p.expand e; exact h

theorem Stands.tag (s : Stands C cs K) {x : Idx} {ts' : List ValType} {what : String} : look what K.tags x = .ok ts' ↔
    ∃ tu d ts, C.TAGS[x.toNat]? = some tu ∧ Spec.as_deftype tu = some d ∧ Spec.Expand d (.FUNC ts []) ∧ (∀ t ∈ ts, Good C t) ∧ ts' = ts.map (close cs) := by
  rw [look_ok]
  constructor
  · intro h
    have l : x.toNat < C.TAGS.length := s.tagsSize ▸ (Array.getElem?_eq_some_iff.mp h).1
    obtain ⟨d, ts, a, e, g, h'⟩ := s.tags _ _ (List.getElem?_eq_getElem l)
    exact ⟨_, d, ts, List.getElem?_eq_getElem l, a, e, g, Option.some.inj (h.symm.trans h')⟩
  · rintro ⟨tu, d, ts, t, a, e, _, rfl⟩
    obtain ⟨d₁, ts₁, a', e', _, h⟩ := s.tags _ tu t
    cases a.symm.trans a'
    cases expand_unique e e'; exact h

theorem Stands.local_ (s : Stands C cs K) {x : Idx} {t' : ValType} {what : String} : look what K.locals x = .ok t' ↔ ∃ i t, C.LOCALS[x.toNat]? = some ⟨i, t⟩ ∧ Good C t ∧ t' = close cs t := by
  rw [look_ok, s.locals, List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨i, t⟩, e, rfl⟩; exact ⟨_, _, e, s.goodLocals _ (List.mem_of_getElem? e), rfl⟩
  · rintro ⟨_, _, e, _, rfl⟩; exact ⟨_, e, rfl⟩

theorem Stands.label (s : Stands C cs K) {l : LabelIdx} {ts' : List ValType} : label K l = .ok ts' ↔ ∃ ts, C.LABELS[l.toNat]? = some ts ∧ (∀ t ∈ ts, Good C t) ∧ ts' = ts.map (close cs) := by
  unfold Validation.label
  rw [s.labels, List.getElem?_map]
  cases e : C.LABELS[l.toNat]? with
  | none => simp
  | some ts =>
    simp only [Option.map_some, Except.ok.injEq, Option.some.injEq]
    exact ⟨fun h => ⟨ts, rfl, s.goodLabels ts (List.mem_of_getElem? e), h.symm⟩, fun ⟨_, h, _, h'⟩ => by rw [h', h]⟩

theorem Stands.data (s : Stands C cs K) {y : DataIdx} : data K y = .ok () ↔ C.DATAS[y.toNat]? = some .OK := by
  unfold Validation.data
  rw [s.datas]
  by_cases l : y.toNat < C.DATAS.length
  · simp [l, pure, Except.pure]
  · simp [l, throw, throwThe, MonadExceptOf.throw]

/-! ## Contexts with the same types -/

section
variable {C' : Wasm.Context}

theorem _root_.Wasm.Types.SameTypes.back (h : SameTypes C' C) : SameTypes C C' := ⟨h.1.symm, h.2.symm⟩

theorem ends_congr (same : SameTypes C' C) : {n : Nat} → {a : HeapType} → EndsWithin C n a → EndsWithin C' n a
  | 0, _, h => fun f tus ct u => h f tus ct (same.back.grows.unroll u)
  | _ + 1, _, h => fun f tus ct u tu m => ends_congr same (h f tus ct (same.back.grows.unroll u) tu m)

theorem fit_congr (same : SameTypes C' C) {a : HeapType} (h : Fit C a) : Fit C' a := by
  obtain ⟨known, apart, n, le, short⟩ := h
  exact ⟨known.imp id fun c => c.mono fun _ _ e => same.grows.unroll e, apart, n, le, ends_congr same short⟩

theorem GoodHeap.congr (same : SameTypes C' C) {a : HeapType} (h : GoodHeap C a) : GoodHeap C' a := ⟨heaptype_ok_grows h.1 C' same.grows, fit_congr same h.2⟩

theorem Good.congr (same : SameTypes C' C) {t : ValType} (h : Good C t) : Good C' t := h.imp fun _ => GoodHeap.congr same

theorem val_ok_congr (same : SameTypes C' C) {t : ValType} (h : Spec.Valtype_ok C t) : Spec.Valtype_ok C' t := valtype_of_every ((valtype_every h).imp fun _ h => heaptype_ok_grows h C' same.grows)

theorem val_sub_congr (same : SameTypes C' C) {a b : ValType} (h : Spec.Valtype_sub C a b) : Spec.Valtype_sub C' a b := by
  rcases val_cases.mp h with h | h | ⟨n, x, m, y, e, e', k, s⟩
  · exact val_cases.mpr (.inl h)
  · exact val_cases.mpr (.inr (.inl h))
  · exact val_cases.mpr (.inr (.inr ⟨n, x, m, y, e, e', k, heaptype_sub_grows s C' same.grows⟩))

theorem okAll_congr (same : SameTypes C' C) {ts : List ValType} (h : OkAll C ts) : OkAll C' ts := fun t m => val_ok_congr same (h t m)

theorem subs_congr (same : SameTypes C' C) {as bs : List ValType} (h : Spec.Resulttype_sub C as bs) : Spec.Resulttype_sub C' as bs :=
  results_parts.mpr ⟨(results_parts.mp h).1, fun a b m => val_sub_congr same ((results_parts.mp h).2 a b m)⟩

theorem Has.congr (same : SameTypes C' C) {st : Stack} {ts : List ValType} (h : Has C st ts) : Has C' st ts :=
  have ⟨lo, hi, e, sub, un⟩ := h
  ⟨lo, hi, e, subs_congr same sub, un⟩

theorem Gives.congr (same : SameTypes C' C) {st : Stack} {ts : List ValType} (h : Gives C st ts) : Gives C' st ts :=
  have ⟨lo, e, ok, un⟩ := h
  ⟨lo, e, okAll_congr same ok, un⟩

theorem ClosedVal.congr (same : SameTypes C' C) {t : ValType} (h : ClosedVal C cs t) : ClosedVal C' cs t :=
  h.imp fun _ c => ⟨c.stays, heaptype_ok_grows c.ok C' same.grows, fit_congr same c.fit⟩

theorem ClosedAll.congr (same : SameTypes C' C) {ts : List ValType} (h : ClosedAll C cs ts) : ClosedAll C' cs ts := fun t m => (h t m).congr same

theorem Ready.congr (same : SameTypes C' C) (r : Ready C cs) : Ready C' cs where
  valid := ⟨fun i d e => by rw [same.1] at e ⊢; exact r.valid.types i d e, by
    obtain ⟨C₁, s, all⟩ := r.valid.recs
    exact ⟨C₁, ⟨s.1.trans same.1.symm, s.2.trans same.2.symm⟩, fun i st e => all i st (by rw [← same.2]; exact e)⟩⟩
  closed := ⟨r.closed.small, by rw [same.1]; exact r.closed.clos, by rw [same.1]; exact r.closed.each⟩
  alone := by rw [same.2]; exact r.alone
  fit := fun y d e => fit_congr same (r.fit y d (by rw [← same.1]; exact e))

end

/-- What a block, a clause or a function changes: the labels, the clauses, the locals and the results. -/
theorem Stands.change (s : Stands C cs K) {labels : List ResultType} {catches : List Nat} {locals : List LocalType} {results : Option ResultType}
    (goodLabels : ∀ ts ∈ labels, ∀ t ∈ ts, Good C t) (goodLocals : ∀ lt ∈ locals, Good C lt.valtype) (goodResults : ∀ ts ∈ results, ∀ t ∈ ts, Good C t) :
    Stands { C with LABELS := labels, CATCHES := catches, LOCALS := locals, RETURN := results } cs
      { K with labels := labels.map (·.map (close cs)), catches := catches, locals := (locals.map fun lt => close cs lt.valtype).toArray, results := results.map (·.map (close cs)) } := by
  have same : SameTypes { C with LABELS := labels, CATCHES := catches, LOCALS := locals, RETURN := results } C := ⟨rfl, rfl⟩
  exact {
    ready := s.ready.congr same
    types := s.types
    shapesSize := s.shapesSize
    shapes := fun x d e => have ⟨ct, ex, g, n, h⟩ := s.shapes x d e; ⟨ct, ex, g.imp fun _ => GoodHeap.congr same, n, h⟩
    tagsSize := s.tagsSize
    tags := fun x tu e => have ⟨d, ts, a, ex, g, h⟩ := s.tags x tu e; ⟨d, ts, a, ex, fun t m => (g t m).congr same, h⟩
    globals := s.globals
    goodGlobals := fun gt m => (s.goodGlobals gt m).congr same
    mems := s.mems
    tables := s.tables
    goodTables := fun tt m => (s.goodTables tt m).congr same
    funcsSize := s.funcsSize
    funcs := fun x d e => have ⟨g, ts, us, ex, p, q, h⟩ := s.funcs x d e; ⟨g.congr same, ts, us, ex, fun t m => (p t m).congr same, fun t m => (q t m).congr same, h⟩
    datas := s.datas
    elems := s.elems
    goodElems := fun rt m => (s.goodElems rt m).congr same
    refs := s.refs
    locals := rfl
    goodLocals := fun lt m => (goodLocals lt m).congr same
    labels := rfl
    goodLabels := fun ts m t m' => (goodLabels ts m t m').congr same
    catches := rfl
    results := rfl
    goodResults := fun ts m t m' => (goodResults ts m t m').congr same }

/-- Inside of a block: one label more. -/
theorem Stands.block (s : Stands C cs K) {us : List ValType} (g : ∀ t ∈ us, Good C t) :
    Stands { C with LABELS := [us] ++ C.LABELS } cs { K with labels := us.map (close cs) :: K.labels } := by
  have := s.change (labels := us :: C.LABELS) (catches := C.CATCHES) (locals := C.LOCALS) (results := C.RETURN)
    (fun ts m => by rcases List.mem_cons.mp m with rfl | m; exact g; exact s.goodLabels ts m) s.goodLocals s.goodResults
  rw [← s.locals, ← s.results, List.map_cons, ← s.labels] at this
  rw [s.catches]
  exact this

/-- Inside of a clause: one label more, which `rethrow` can name. -/
theorem Stands.clause (s : Stands C cs K) {us : List ValType} (g : ∀ t ∈ us, Good C t) :
    Stands { C with LABELS := [us] ++ C.LABELS, CATCHES := [C.LABELS.length] ++ C.CATCHES } cs { K with labels := us.map (close cs) :: K.labels, catches := K.labels.length :: K.catches } := by
  have := s.change (labels := us :: C.LABELS) (catches := C.LABELS.length :: C.CATCHES) (locals := C.LOCALS) (results := C.RETURN)
    (fun ts m => by rcases List.mem_cons.mp m with rfl | m; exact g; exact s.goodLabels ts m) s.goodLocals s.goodResults
  rw [← s.locals, ← s.results, List.map_cons, ← s.labels] at this
  have len : K.labels.length = C.LABELS.length := by rw [s.labels]; simp
  rw [s.catches, len]
  exact this

/-- With other locals that have a value: the algorithm has the same context. -/
theorem Stands.locals_ (s : Stands C cs K) {locals : List LocalType} (same : locals.map (·.valtype) = C.LOCALS.map (·.valtype)) : Stands { C with LOCALS := locals } cs K := by
  have types : (locals.map fun lt => close cs lt.valtype) = C.LOCALS.map fun lt => close cs lt.valtype := by
    have := congrArg (List.map (close cs)) same; simpa [List.map_map, Function.comp_def] using this
  have := s.change (labels := C.LABELS) (catches := C.CATCHES) (locals := locals) (results := C.RETURN) s.goodLabels (fun lt m => by
    have : lt.valtype ∈ C.LOCALS.map (·.valtype) := by rw [← same]; exact List.mem_map_of_mem (f := fun lt : LocalType => lt.valtype) m
    obtain ⟨lt', m', e⟩ := List.mem_map.mp this
    exact e ▸ s.goodLocals lt' m') s.goodResults
  rw [types, ← s.locals, ← s.results, ← s.labels] at this
  have e : K = { K with catches := C.CATCHES } := by rw [← s.catches]
  rw [e]
  exact this

end Wasm.Validation
