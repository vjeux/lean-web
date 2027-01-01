import Wasm.Validation.Groups

/-!
# Imports and definitions of functions, tables, memories, globals and tags

Each adds something to the context. In the context of the rules it has the closed type, and so has validation (spec 016 FR16).
-/

namespace Wasm.Validation

open Types

variable {C : Wasm.Context} {cs : List DefType} {K : Context}

/-! ## The context behind the types -/

/-- A type of a module is good beside all others: what it names stands before it. -/
theorem good_def (r : Ready C cs) {x : Nat} {d : DefType} (e : C.TYPES[x]? = some d) : GoodHeap C d.toHeapType := by
  obtain ⟨C', m, le, t, alone, ok⟩ := r.valid.types x d e
  have ok : Spec.Deftype_ok C d := deftype_ok_grows ok C (grows_prefix r.valid r.closed (more := C.TYPES.drop m) (by rw [t, List.take_append_drop]) alone)
  exact ⟨use_heap d ▸ .typeuse (.deftype ok), r.fit x d e⟩

/-- Behind its types, a module has nothing but them. -/
theorem stands_types (s : Shaped C cs K) (empty : C = { TYPES := C.TYPES, TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] })
    (empty' : K = { types := K.types, shapes := K.shapes }) : Stands C cs K := by
  have valid := s.typed.valid
  have k := s.typed.closed
  have own := s.typed.own
  have alone := s.typed.alone
  have fits : ∀ (y : Nat) (d : DefType), C.TYPES[y]? = some d → Fit C d.toHeapType := fun y d at_ => by
    have size : y ≤ longest := by
      have small := k.small
      rw [k.each, List.length_map] at small
      exact Nat.le_of_lt (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 small)
    have apart : ∀ i, d.toHeapType ≠ .REC i := fun i h => by cases d; cases h
    exact ⟨.inr ((chainedContext valid).types y d at_), apart, y, size, short_chains valid own y d at_⟩
  have r : Ready C cs := ⟨valid, k, alone, fits⟩
  generalize T : C.TYPES = types at empty
  generalize T' : K.types = types' at empty'
  generalize S' : K.shapes = shapes' at empty'
  subst empty; subst empty'
  exact {
    ready := r
    types := s.types
    shapesSize := s.size
    shapes := fun x d e => by
      obtain ⟨f, us, ct, un⟩ : ∃ f us ct, Spec.unrolldt d = some (.SUB f us ct) := by obtain ⟨un, _⟩ := id ((chainedContext valid).types x d e); exact ⟨_, _, _, un⟩
      have names : ct.Every (GoodHeap _) := unrolled_names own e un (fun ht a => goodHeap_abs a) (fun y d e => good_index r e) fun y d e => good_def r e
      refine ⟨ct, .mk un, names, s.bottom x d f us ct e un, ?_⟩
      have at_ := s.shapes x
      have here : cs[x]? = some (d.subst (closing cs)) := by
        have := congrArg (·[x]?) k.each
        exact this.trans (by rw [List.getElem?_map, e]; rfl)
      rw [here, Option.bind_some, (unroll_closed un).2] at at_
      exact at_
    tagsSize := rfl
    tags := fun x tu e => by simp at e
    globals := rfl
    goodGlobals := fun gt m => by cases m
    mems := rfl
    tables := rfl
    goodTables := fun tt m => by cases m
    funcsSize := rfl
    funcs := fun x d e => by simp at e
    datas := rfl
    elems := rfl
    goodElems := fun rt m => by cases m
    refs := fun x => by simp
    locals := rfl
    goodLocals := fun lt m => by cases m
    labels := rfl
    goodLabels := fun ts m => by cases m
    catches := rfl
    results := rfl
    goodResults := fun ts m => by cases m }

/-! ## More in the context -/

/-- What closing changes of a type: nothing more when it is closed again, and it is good if it was. -/
theorem good_closed (r : Ready C cs) {ht : HeapType} (g : GoodHeap C ht) : GoodHeap C (ht.subst (closing cs)) := have c := closed_of r g.1 g.2; ⟨c.ok, c.fit⟩

theorem goodVal_closed (r : Ready C cs) {t : ValType} (g : Good C t) : Good C (close cs t) := by cases t <;> first | trivial | exact good_closed r g

theorem close_twice (r : Ready C cs) {t : ValType} (g : Good C t) : close cs (close cs t) = close cs t := (g.closed r).stays

/-- The external type that the rules add to the context, and that a module type has: closed. -/
abbrev closeExtern (cs : List DefType) (xt : ExternType) : ExternType := xt.subst (closing cs)

/-! Each space by itself: what validation has for what the rules have. -/

def TagsStand (C : Wasm.Context) (cs : List DefType) (TAGS : List TagType) (tags : Array (List ValType)) : Prop :=
  tags.size = TAGS.length ∧ ∀ (x : Nat) (tu : TagType), TAGS[x]? = some tu → ∃ d ts, Spec.as_deftype tu = some d ∧ Spec.Expand d (.FUNC ts []) ∧ (∀ t ∈ ts, Good C t) ∧ tags[x]? = some (ts.map (close cs))

def GlobalsStand (C : Wasm.Context) (cs : List DefType) (GLOBALS : List GlobalType) (globals : Array GlobalType) : Prop :=
  globals = (GLOBALS.map fun gt => (⟨gt.mut?, close cs gt.valtype⟩ : GlobalType)).toArray ∧ ∀ gt ∈ GLOBALS, Good C gt.valtype

def TablesStand (C : Wasm.Context) (cs : List DefType) (TABLES : List TableType) (tables : Array TableType) : Prop :=
  tables = (TABLES.map fun tt => (⟨tt.addrtype, tt.limits, ⟨tt.reftype.null?, tt.reftype.heaptype.subst (closing cs)⟩⟩ : TableType)).toArray ∧ ∀ tt ∈ TABLES, GoodHeap C tt.reftype.heaptype

def FuncsStand (C : Wasm.Context) (cs : List DefType) (FUNCS : List DefType) (funcs : Array (DefType × List ValType × List ValType)) : Prop :=
  funcs.size = FUNCS.length ∧ ∀ (x : Nat) (d : DefType), FUNCS[x]? = some d → GoodHeap C d.toHeapType ∧ ∃ ts us, Spec.Expand d (.FUNC ts us) ∧ (∀ t ∈ ts, Good C t) ∧ (∀ t ∈ us, Good C t) ∧
    funcs[x]? = some (d.subst (closing cs), ts.map (close cs), us.map (close cs))

def ElemsStand (C : Wasm.Context) (cs : List DefType) (ELEMS : List ElemType) (elems : Array RefType) : Prop :=
  elems = (ELEMS.map fun rt => (⟨rt.null?, rt.heaptype.subst (closing cs)⟩ : RefType)).toArray ∧ ∀ rt ∈ ELEMS, GoodHeap C rt.heaptype

section
variable {C' : Wasm.Context} (same : SameTypes C' C)
include same

theorem TagsStand.congr {TAGS : List TagType} {tags : Array (List ValType)} (h : TagsStand C cs TAGS tags) : TagsStand C' cs TAGS tags :=
  ⟨h.1, fun x tu e => have ⟨d, ts, a, ex, g, h⟩ := h.2 x tu e; ⟨d, ts, a, ex, fun t m => (g t m).congr same, h⟩⟩
theorem GlobalsStand.congr {GLOBALS : List GlobalType} {globals : Array GlobalType} (h : GlobalsStand C cs GLOBALS globals) : GlobalsStand C' cs GLOBALS globals := ⟨h.1, fun gt m => (h.2 gt m).congr same⟩
theorem TablesStand.congr {TABLES : List TableType} {tables : Array TableType} (h : TablesStand C cs TABLES tables) : TablesStand C' cs TABLES tables := ⟨h.1, fun tt m => (h.2 tt m).congr same⟩
theorem FuncsStand.congr {FUNCS : List DefType} {funcs : Array (DefType × List ValType × List ValType)} (h : FuncsStand C cs FUNCS funcs) : FuncsStand C' cs FUNCS funcs :=
  ⟨h.1, fun x d e => have ⟨g, ts, us, ex, p, q, h⟩ := h.2 x d e; ⟨g.congr same, ts, us, ex, fun t m => (p t m).congr same, fun t m => (q t m).congr same, h⟩⟩
theorem ElemsStand.congr {ELEMS : List ElemType} {elems : Array RefType} (h : ElemsStand C cs ELEMS elems) : ElemsStand C' cs ELEMS elems := ⟨h.1, fun rt m => (h.2 rt m).congr same⟩
end

theorem Stands.tags_ (s : Stands C cs K) : TagsStand C cs C.TAGS K.tags := ⟨s.tagsSize, s.tags⟩
theorem Stands.globals_ (s : Stands C cs K) : GlobalsStand C cs C.GLOBALS K.globals := ⟨s.globals, s.goodGlobals⟩
theorem Stands.tables_ (s : Stands C cs K) : TablesStand C cs C.TABLES K.tables := ⟨s.tables, s.goodTables⟩
theorem Stands.funcs_ (s : Stands C cs K) : FuncsStand C cs C.FUNCS K.funcs := ⟨s.funcsSize, s.funcs⟩
theorem Stands.elems_ (s : Stands C cs K) : ElemsStand C cs C.ELEMS K.elems := ⟨s.elems, s.goodElems⟩

/-- A context with these spaces, and the same types. -/
theorem Stands.spaces (s : Stands C cs K) {TAGS : List TagType} {tags : Array (List ValType)} {GLOBALS : List GlobalType} {globals : Array GlobalType} {MEMS : List MemType} {mems : Array MemType} {TABLES : List TableType}
    {tables : Array TableType} {FUNCS : List DefType} {funcs : Array (DefType × List ValType × List ValType)} {DATAS : List DataType} {datas : Nat} {ELEMS : List ElemType} {elems : Array RefType} {REFS : List FuncIdx}
    {refs : Std.HashSet Nat} (ht : TagsStand C cs TAGS tags) (hg : GlobalsStand C cs GLOBALS globals) (hm : mems = MEMS.toArray) (hb : TablesStand C cs TABLES tables) (hf : FuncsStand C cs FUNCS funcs) (hd : datas = DATAS.length)
    (he : ElemsStand C cs ELEMS elems) (hr : ∀ x : Idx, refs.contains x.toNat = true ↔ x ∈ REFS) :
    Stands { C with TAGS := TAGS, GLOBALS := GLOBALS, MEMS := MEMS, TABLES := TABLES, FUNCS := FUNCS, DATAS := DATAS, ELEMS := ELEMS, REFS := REFS } cs
      { K with tags := tags, globals := globals, mems := mems, tables := tables, funcs := funcs, datas := datas, elems := elems, refs := refs } := by
  have same : SameTypes { C with TAGS := TAGS, GLOBALS := GLOBALS, MEMS := MEMS, TABLES := TABLES, FUNCS := FUNCS, DATAS := DATAS, ELEMS := ELEMS, REFS := REFS } C := ⟨rfl, rfl⟩
  exact {
    ready := s.ready.congr same
    types := s.types
    shapesSize := s.shapesSize
    shapes := fun x d e => have ⟨ct, ex, g, n, h⟩ := s.shapes x d e; ⟨ct, ex, g.imp fun _ => GoodHeap.congr same, n, h⟩
    tagsSize := ht.1
    tags := (ht.congr same).2
    globals := hg.1
    goodGlobals := (hg.congr same).2
    mems := hm
    tables := hb.1
    goodTables := (hb.congr same).2
    funcsSize := hf.1
    funcs := (hf.congr same).2
    datas := hd
    elems := he.1
    goodElems := (he.congr same).2
    refs := hr
    locals := s.locals
    goodLocals := fun lt m => (s.goodLocals lt m).congr same
    labels := s.labels
    goodLabels := fun ts m t m' => (s.goodLabels ts m t m').congr same
    catches := s.catches
    results := s.results
    goodResults := fun ts m t m' => (s.goodResults ts m t m').congr same }

/-- What is at a place of two lists one after the other. -/
theorem get_append {α : Type} {as bs : List α} {x : Nat} {a : α} (e : (as ++ bs)[x]? = some a) : as[x]? = some a ∨ ∃ i, x = as.length + i ∧ bs[i]? = some a := by
  by_cases l : x < as.length
  · exact .inl (by rwa [List.getElem?_append_left l] at e)
  · exact .inr ⟨x - as.length, by omega, by rwa [List.getElem?_append_right (by omega)] at e⟩

theorem TagsStand.append {TAGS jts : List TagType} {tags more : Array (List ValType)} (h : TagsStand C cs TAGS tags) (k : TagsStand C cs jts more) : TagsStand C cs (TAGS ++ jts) (tags ++ more) := by
  have len := h.1
  refine ⟨by simp [h.1, k.1], fun x tu e => ?_⟩
  rcases get_append e with e | ⟨i, rfl, e'⟩
  · obtain ⟨d, ts, a, ex, p, h⟩ := h.2 x tu e
    exact ⟨d, ts, a, ex, p, by rw [Array.getElem?_append_left (by rw [len]; exact (List.getElem?_eq_some_iff.mp e).1)]; exact h⟩
  · obtain ⟨d, ts, a, ex, p, h⟩ := k.2 i tu e'
    exact ⟨d, ts, a, ex, p, by rw [Array.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left]; exact h⟩

theorem FuncsStand.append {FUNCS dts : List DefType} {funcs more : Array (DefType × List ValType × List ValType)} (h : FuncsStand C cs FUNCS funcs) (k : FuncsStand C cs dts more) : FuncsStand C cs (FUNCS ++ dts) (funcs ++ more) := by
  have len := h.1
  refine ⟨by simp [h.1, k.1], fun x d e => ?_⟩
  rcases get_append e with e | ⟨i, rfl, e'⟩
  · obtain ⟨g, ts, us, ex, p, q, h⟩ := h.2 x d e
    exact ⟨g, ts, us, ex, p, q, by rw [Array.getElem?_append_left (by rw [len]; exact (List.getElem?_eq_some_iff.mp e).1)]; exact h⟩
  · obtain ⟨g, ts, us, ex, p, q, h⟩ := k.2 i d e'
    exact ⟨g, ts, us, ex, p, q, by rw [Array.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left]; exact h⟩

theorem GlobalsStand.append {GLOBALS gts : List GlobalType} {globals more : Array GlobalType} (h : GlobalsStand C cs GLOBALS globals) (k : GlobalsStand C cs gts more) : GlobalsStand C cs (GLOBALS ++ gts) (globals ++ more) :=
  ⟨by rw [h.1, k.1, List.map_append]; simp, fun gt m => (List.mem_append.mp m).elim (h.2 gt) (k.2 gt)⟩

theorem TablesStand.append {TABLES tts : List TableType} {tables more : Array TableType} (h : TablesStand C cs TABLES tables) (k : TablesStand C cs tts more) : TablesStand C cs (TABLES ++ tts) (tables ++ more) :=
  ⟨by rw [h.1, k.1, List.map_append]; simp, fun tt m => (List.mem_append.mp m).elim (h.2 tt) (k.2 tt)⟩

theorem Stands.add_globals (s : Stands C cs K) {gts : List GlobalType} (g : ∀ gt ∈ gts, Good C gt.valtype) :
    Stands { C with GLOBALS := C.GLOBALS ++ gts } cs { K with globals := K.globals ++ (gts.map fun gt => (⟨gt.mut?, close cs gt.valtype⟩ : GlobalType)).toArray } :=
  s.spaces s.tags_ (s.globals_.append ⟨rfl, g⟩) s.mems s.tables_ s.funcs_ s.datas s.elems_ s.refs

theorem Stands.add_mems (s : Stands C cs K) {mts : List MemType} : Stands { C with MEMS := C.MEMS ++ mts } cs { K with mems := K.mems ++ mts.toArray } :=
  s.spaces s.tags_ s.globals_ (by rw [s.mems]; simp) s.tables_ s.funcs_ s.datas s.elems_ s.refs

theorem Stands.add_tables (s : Stands C cs K) {tts : List TableType} (g : ∀ tt ∈ tts, GoodHeap C tt.reftype.heaptype) :
    Stands { C with TABLES := C.TABLES ++ tts } cs { K with tables := K.tables ++ (tts.map fun tt => (⟨tt.addrtype, tt.limits, ⟨tt.reftype.null?, tt.reftype.heaptype.subst (closing cs)⟩⟩ : TableType)).toArray } :=
  s.spaces s.tags_ s.globals_ s.mems (s.tables_.append ⟨rfl, g⟩) s.funcs_ s.datas s.elems_ s.refs

theorem Stands.add_funcs (s : Stands C cs K) {dts : List DefType} {funcs : Array (DefType × List ValType × List ValType)} (h : FuncsStand C cs dts funcs) : Stands { C with FUNCS := C.FUNCS ++ dts } cs { K with funcs := K.funcs ++ funcs } :=
  s.spaces s.tags_ s.globals_ s.mems s.tables_ (s.funcs_.append h) s.datas s.elems_ s.refs

theorem Stands.add_tags (s : Stands C cs K) {jts : List TagType} {tags : Array (List ValType)} (h : TagsStand C cs jts tags) : Stands { C with TAGS := C.TAGS ++ jts } cs { K with tags := K.tags ++ tags } :=
  s.spaces (s.tags_.append h) s.globals_ s.mems s.tables_ s.funcs_ s.datas s.elems_ s.refs

/-! ## Imports -/

/-- An external type as a module has it: type uses are indices, and heap types abstract ones or indices. -/
def ExternWritten : ExternType → Prop
  | .TAG tu | .FUNC tu => ∃ x, tu = .IDX x
  | .GLOBAL gt => gt.valtype.Every WrittenHeap
  | .MEM _ => True
  | .TABLE tt => WrittenHeap tt.reftype.heaptype

/-- The type uses that are indices expand to what stands there. -/
theorem index_expands {x : TypeIdx} {ct : CompType} : (Spec.Typeuse_ok C (.IDX x) ∧ Spec.Expand_use (.IDX x) C ct) ↔ ∃ d, C.TYPES[x.toNat]? = some d ∧ Spec.Expand d ct := by
  constructor
  · rintro ⟨_, h⟩
    generalize e : TypeUse.IDX x = tu at h
    cases h with
    | deftype => rename_i d _ _; cases d; cases e
    | typeidx t ex => cases e; exact ⟨_, t, ex⟩
  · rintro ⟨d, t, ex⟩; exact ⟨.typeidx t, .typeidx t ex⟩

/-- `Tagtype_ok` of an index, and the type that the tag has. -/
theorem tagtype_iff (s : Stands C cs K) {x : TypeIdx} {d' : DefType} {ts' : List ValType} : tagtype K (.IDX x) = .ok (d', ts') ↔
    ∃ d ts, Spec.Tagtype_ok C (.IDX x) ∧ C.TYPES[x.toNat]? = some d ∧ Parts C cs d ts [] ∧ d' = d.subst (closing cs) ∧ ts' = ts.map (close cs) := by
  rw [tagtype_ok s]
  refine exists_congr fun d => exists_congr fun ts => ⟨fun ⟨t, p, a, b⟩ => ⟨?_, t, p, a, b⟩, fun ⟨_, t, p, a, b⟩ => ⟨t, p, a, b⟩⟩
  obtain ⟨a, b⟩ := index_expands.mpr ⟨d, t, p.expand⟩
  exact .mk a b

theorem tag_parts (s : Stands C cs K) {x : TypeIdx} (h : Spec.Tagtype_ok C (.IDX x)) : ∃ d ts, C.TYPES[x.toNat]? = some d ∧ Parts C cs d ts [] := by
  cases h with
  | mk a b => obtain ⟨d, t, ex⟩ := index_expands.mp ⟨a, b⟩; exact ⟨d, _, t, parts_of s t ex⟩

/-- The closed definition and its closed parts, which validation has in the context. -/
theorem parts_closed (r : Ready C cs) {d : DefType} {ts us : List ValType} (p : Parts C cs d ts us) : Parts C cs (d.subst (closing cs)) (ts.map (close cs)) (us.map (close cs)) := by
  refine ⟨?_, fun t m => ?_, fun t m => ?_⟩
  · have := expand_subst (closes r.valid r.closed r.alone) p.expand
    simpa only [CompType.subst, valuesSubst_eq] using this
  · obtain ⟨u, m', rfl⟩ := List.mem_map.mp m; exact goodVal_closed r (p.params u m')
  · obtain ⟨u, m', rfl⟩ := List.mem_map.mp m; exact goodVal_closed r (p.results u m')

theorem close_all_twice (r : Ready C cs) {ts : List ValType} (g : ∀ t ∈ ts, Good C t) : (ts.map (close cs)).map (close cs) = ts.map (close cs) := by
  rw [List.map_map]; exact List.map_congr_left fun t m => close_twice r (g t m)

/-- What the rules add to a context for an external type. -/
def addSpec (C : Wasm.Context) : ExternType → Wasm.Context
  | .TAG tu => { C with TAGS := C.TAGS ++ [tu] }
  | .GLOBAL gt => { C with GLOBALS := C.GLOBALS ++ [gt] }
  | .MEM mt => { C with MEMS := C.MEMS ++ [mt] }
  | .TABLE tt => { C with TABLES := C.TABLES ++ [tt] }
  | .FUNC tu => { C with FUNCS := C.FUNCS ++ (Spec.as_deftype tu).toList }

theorem use_as (d : DefType) : Spec.as_deftype d.toTypeUse = some d := by obtain ⟨⟩ := d; rfl

/-- One tag more, by its closed type. -/
theorem Stands.add_tag (s : Stands C cs K) {d : DefType} {ts : List ValType} (p : Parts C cs d ts []) :
    Stands { C with TAGS := C.TAGS ++ [(d.subst (closing cs)).toTypeUse] } cs { K with tags := K.tags ++ [ts.map (close cs)].toArray } := by
  have r := s.ready
  have c := parts_closed r p
  refine s.add_tags (jts := [(d.subst (closing cs)).toTypeUse]) ⟨rfl, fun i tu e => ?_⟩
  cases i with
  | zero => cases e; exact ⟨_, _, use_as _, c.expand, c.params, by rw [close_all_twice r p.params]; rfl⟩
  | succ i => simp at e

/-- One function more, by its closed type. -/
theorem Stands.add_func (s : Stands C cs K) {x : TypeIdx} {d : DefType} {ts us : List ValType} (t : C.TYPES[x.toNat]? = some d) (p : Parts C cs d ts us) :
    Stands { C with FUNCS := C.FUNCS ++ [d.subst (closing cs)] } cs { K with funcs := K.funcs ++ [(d.subst (closing cs), ts.map (close cs), us.map (close cs))].toArray } := by
  have r := s.ready
  have c := parts_closed r p
  have g : GoodHeap C (d.subst (closing cs)).toHeapType := def_subst d (closing cs) ▸ good_closed r (good_def r t)
  refine s.add_funcs (dts := [d.subst (closing cs)]) ⟨rfl, fun i d' e => ?_⟩
  cases i with
  | zero => cases e; exact ⟨g, _, _, c.expand, c.params, c.results, by rw [close_all_twice r p.params, close_all_twice r p.results, subst_again r.valid r.closed]; rfl⟩
  | succ i => simp at e

/-- `Externtype_ok`, and the closed type that the import has in the context. -/
theorem addExtern_ok (s : Stands C cs K) {xt : ExternType} (w : ExternWritten xt) :
    (∀ K' xt', addExtern K xt = .ok (K', xt') → Spec.Externtype_ok C xt) ∧
      (Spec.Externtype_ok C xt → ∃ K', addExtern K xt = .ok (K', closeExtern cs xt) ∧ Stands (addSpec C (closeExtern cs xt)) cs K') := by
  have r := s.ready
  cases xt with
  | TAG tu =>
    obtain ⟨x, rfl⟩ := w
    have run : addExtern K (.TAG (.IDX x)) = (tagtype K (.IDX x) >>= fun (dt, ts) => pure ({ K with tags := K.tags.push ts }, .TAG dt.toTypeUse)) := rfl
    refine ⟨fun K' xt' h => ?_, fun h => ?_⟩
    · rw [run, do_ok] at h
      obtain ⟨⟨_, _⟩, h, _⟩ := h
      obtain ⟨_, _, ok, _⟩ := (tagtype_iff s).mp h
      exact .tag ok
    · cases h with
      | tag ok =>
        obtain ⟨d, ts, t, p⟩ := tag_parts s ok
        have c : closing cs (.IDX x) = (d.subst (closing cs)).toTypeUse := closing_index r.closed t
        refine ⟨_, by rw [run, do_ok]; exact ⟨_, (tagtype_iff s).mpr ⟨d, ts, ok, t, p, rfl, rfl⟩, by show _ = Except.ok (_, ExternType.TAG (closing cs (.IDX x))); rw [c]; rfl⟩, ?_⟩
        show Stands { C with TAGS := C.TAGS ++ [closing cs (.IDX x)] } cs _
        rw [c]
        simpa using s.add_tag p
  | GLOBAL gt =>
    have w' : gt.valtype.Every SyntaxOnly := ValType.Every.imp (fun _ h => h.1) w
    have run : addExtern K (.GLOBAL gt) = (globaltype K gt >>= fun gt => pure ({ K with globals := K.globals.push gt }, .GLOBAL gt)) := rfl
    refine ⟨fun K' xt' h => ?_, fun h => ?_⟩
    · rw [run, do_ok] at h
      obtain ⟨_, h, _⟩ := h
      exact .global_ ((globaltype_ok s w').mp h).1
    · cases h with
      | global_ ok =>
        have g : Good C gt.valtype := by cases ok with | mk ok => exact goodVal_written r w' ok
        refine ⟨_, by rw [run, do_ok]; exact ⟨_, (globaltype_ok s w').mpr ⟨ok, rfl⟩, rfl⟩, ?_⟩
        have := s.add_globals (gts := [⟨gt.mut?, close cs gt.valtype⟩]) fun gt' m => by rw [List.mem_singleton.mp m]; exact goodVal_closed r g
        show Stands { C with GLOBALS := C.GLOBALS ++ [⟨gt.mut?, close cs gt.valtype⟩] } cs _
        simpa [close_twice r g] using this
  | MEM mt =>
    have run : addExtern K (.MEM mt) = (memtype mt >>= fun mt => pure ({ K with mems := K.mems.push mt }, .MEM mt)) := rfl
    refine ⟨fun K' xt' h => ?_, fun h => ?_⟩
    · rw [run, do_ok] at h
      obtain ⟨_, h, _⟩ := h
      exact .mem (memtype_ok.mp h).1
    · cases h with
      | mem ok =>
        refine ⟨_, by rw [run, do_ok]; exact ⟨_, (memtype_ok (C := C)).mpr ⟨ok, rfl⟩, rfl⟩, ?_⟩
        have := s.add_mems (mts := [mt])
        show Stands { C with MEMS := C.MEMS ++ [mt] } cs _
        simpa using this
  | TABLE tt =>
    have w' : SyntaxOnly tt.reftype.heaptype := And.left w
    have run : addExtern K (.TABLE tt) = (tabletype K tt >>= fun tt => pure ({ K with tables := K.tables.push tt }, .TABLE tt)) := rfl
    refine ⟨fun K' xt' h => ?_, fun h => ?_⟩
    · rw [run, do_ok] at h
      obtain ⟨_, h, _⟩ := h
      exact .table ((tabletype_ok s w').mp h).1
    · cases h with
      | table ok =>
        have g : GoodHeap C tt.reftype.heaptype := by cases ok with | mk _ _ ok => exact good_written r w' (ref_ok'.mp ok)
        refine ⟨_, by rw [run, do_ok]; exact ⟨_, (tabletype_ok s w').mpr ⟨ok, rfl⟩, rfl⟩, ?_⟩
        have := s.add_tables (tts := [⟨tt.addrtype, tt.limits, ⟨tt.reftype.null?, tt.reftype.heaptype.subst (closing cs)⟩⟩]) fun tt' m => by rw [List.mem_singleton.mp m]; exact good_closed r g
        show Stands { C with TABLES := C.TABLES ++ [⟨tt.addrtype, tt.limits, ⟨tt.reftype.null?, tt.reftype.heaptype.subst (closing cs)⟩⟩] } cs _
        simpa [heap_again r] using this
  | FUNC tu =>
    obtain ⟨x, rfl⟩ := w
    have run : addExtern K (.FUNC (.IDX x)) = (functype K x >>= fun (ts, us) => look "type" K.types x >>= fun dt => pure ({ K with funcs := K.funcs.push (dt, ts, us) }, .FUNC dt.toTypeUse)) := rfl
    refine ⟨fun K' xt' h => ?_, fun h => ?_⟩
    · rw [run, do_ok] at h
      obtain ⟨⟨_, _⟩, h, _⟩ := h
      obtain ⟨d, ts, us, t, p, _⟩ := (functype_ok s).mp h
      obtain ⟨a, b⟩ := index_expands.mpr ⟨d, t, p.expand⟩
      exact .func a b
    · cases h with
      | func a b =>
        obtain ⟨d, t, ex⟩ := index_expands.mp ⟨a, b⟩
        have p := parts_of s t ex
        have c : closing cs (.IDX x) = (d.subst (closing cs)).toTypeUse := closing_index r.closed t
        refine ⟨_, by rw [run]; simp only [do_ok]; exact ⟨_, (functype_ok s).mpr ⟨d, _, _, t, p, rfl, rfl⟩, _, s.type.mpr ⟨d, t, rfl⟩, by show _ = Except.ok (_, ExternType.FUNC (closing cs (.IDX x))); rw [c]; rfl⟩, ?_⟩
        show Stands { C with FUNCS := C.FUNCS ++ (Spec.as_deftype (closing cs (.IDX x))).toList } cs _
        rw [c, use_as]
        simpa using s.add_func t p

/-! ## All imports -/

/-- The context of the rules with the closed types of the imports: what is in each space, in order. -/
def importSpec (C : Wasm.Context) (xts : List ExternType) : Wasm.Context :=
  { C with TAGS := C.TAGS ++ Spec.tagsxt xts, GLOBALS := C.GLOBALS ++ Spec.globalsxt xts, MEMS := C.MEMS ++ Spec.memsxt xts, TABLES := C.TABLES ++ Spec.tablesxt xts, FUNCS := C.FUNCS ++ Spec.funcsxt xts }

theorem importSpec_cons {xt : ExternType} {xts : List ExternType} (def_ : ∀ tu, xt = .FUNC tu → ∃ d : DefType, tu = d.toTypeUse) : importSpec (addSpec C xt) xts = importSpec C (xt :: xts) := by
  cases xt with
  | FUNC tu =>
    obtain ⟨d, rfl⟩ := def_ tu rfl
    obtain ⟨rt, i⟩ := d
    simp only [importSpec, addSpec, DefType.toTypeUse, Spec.as_deftype, Option.toList, Spec.tagsxt, Spec.globalsxt, Spec.memsxt, Spec.tablesxt, Spec.funcsxt, List.append_assoc]
  | _ => simp only [importSpec, addSpec, Spec.tagsxt, Spec.globalsxt, Spec.memsxt, Spec.tablesxt, Spec.funcsxt, List.append_assoc]

/-- The types of a context and whether it has recursive ones around don't change with what is imported. -/
theorem externtype_ok_congr {C' : Wasm.Context} (same : SameTypes C' C) {xt : ExternType} (h : Spec.Externtype_ok C xt) : Spec.Externtype_ok C' xt := by
  have ex {tu : TypeUse} {ct : CompType} (h : Spec.Expand_use tu C ct) : Spec.Expand_use tu C' ct := by
    cases h with
    | deftype h => exact .deftype h
    | typeidx t h => exact .typeidx (by rw [same.1]; exact t) h
  cases h with
  | tag h => cases h with | mk a b => exact .tag (.mk (typeuse_ok_congr a C' same) (ex b))
  | global_ h => cases h with | mk a => exact .global_ (.mk (val_ok_congr same a))
  | mem h => cases h with | mk a b c => exact .mem (.mk a (by cases b with | mk x y z => exact .mk x y z) c)
  | table h => cases h with | mk a b c => exact .table (.mk a (by cases b with | mk x y z => exact .mk x y z) (by cases c with | mk c => exact .mk (heaptype_ok_grows c C' same.grows)))
  | func a b => exact .func (typeuse_ok_congr a C' same) (ex b)

theorem addSpec_same {xt : ExternType} : SameTypes (addSpec C xt) C := by cases xt <;> exact ⟨rfl, rfl⟩

theorem extern_def (r : Ready C cs) {xt : ExternType} (w : ExternWritten xt) (ok : Spec.Externtype_ok C xt) : ∀ tu, closeExtern cs xt = .FUNC tu → ∃ d : DefType, tu = d.toTypeUse := by
  intro tu e
  cases xt with
  | FUNC tu' =>
    obtain ⟨x, rfl⟩ := w
    cases ok with
    | func a b =>
      obtain ⟨d, t, _⟩ := index_expands.mp ⟨a, b⟩
      cases e
      exact ⟨_, closing_index r.closed t⟩
  | _ => cases e

/-- `Import_ok`, one import after the other: they are accepted if each is valid, and behind them the context has the closed types of all. -/
theorem addImports_ok : (is : List Import) → {C : Wasm.Context} → {K : Context} → Stands C cs K → (∀ i ∈ is, ExternWritten i.externtype) → (xts : Array ExternType) →
    (∀ K' xts', addImports K xts is = .ok (K', xts') → ∀ i ∈ is, Spec.Externtype_ok C i.externtype) ∧
      ((∀ i ∈ is, Spec.Externtype_ok C i.externtype) → ∃ K', addImports K xts is = .ok (K', xts ++ (is.map fun i => closeExtern cs i.externtype).toArray) ∧ Stands (importSpec C (is.map fun i => closeExtern cs i.externtype)) cs K')
  | [], C, K, s, _, xts => ⟨fun _ _ _ _ m => (by cases m), fun _ => ⟨K, by simp [addImports, pure, Except.pure], by simpa [importSpec, Spec.tagsxt, Spec.globalsxt, Spec.memsxt, Spec.tablesxt, Spec.funcsxt] using s⟩⟩
  | i :: is, C, K, s, w, xts => by
    obtain ⟨sound, complete⟩ := addExtern_ok s (w i (by simp))
    have run : addImports K xts (i :: is) = (addExtern K i.externtype >>= fun (K, xt) => addImports K (xts.push xt) is) := by
      unfold addImports
      rw [List.foldlM_cons]
      simp only [bind_assoc, pure_bind]
    have w' : ∀ i ∈ is, ExternWritten i.externtype := fun j m => w j (by simp [m])
    constructor
    · intro K' xts' h
      rw [run, do_ok] at h
      obtain ⟨⟨K₁, xt⟩, h₁, h₂⟩ := h
      have ok := sound _ _ h₁
      obtain ⟨K₂, e, s₁⟩ := complete ok
      cases h₁.symm.trans e
      have rest := (addImports_ok is s₁ w' _).1 _ _ h₂
      intro j m
      rcases List.mem_cons.mp m with rfl | m
      · exact ok
      · exact externtype_ok_congr addSpec_same.back (rest j m)
    · intro ok
      have here := ok i (by simp)
      obtain ⟨K₁, e, s₁⟩ := complete here
      obtain ⟨K₂, e', s₂⟩ := (addImports_ok is s₁ w' (xts.push (closeExtern cs i.externtype))).2 fun j m => externtype_ok_congr addSpec_same (ok j (by simp [m]))
      refine ⟨K₂, by rw [run, e]; exact e'.trans (by simp), ?_⟩
      rw [importSpec_cons (extern_def s.ready (w i (by simp)) here)] at s₂
      exact s₂

end Wasm.Validation
