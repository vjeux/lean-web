import Wasm.Validation.Modules
import Wasm.Validation.Parts

/-!
# A module is accepted exactly when the rules derive a type for it

`Module_ok` is one rule with all lists of a module at once, and `validate` goes from one list to the next. Both say the same of a module, `Conditions`, in the same contexts: that of the types, that of constant expressions
and that of everything (spec 016 FR16).
-/

namespace Wasm.Validation

open Types

/-! ## Closing external types -/

/-- The source's substitution for all indices, for any syntax that it is defined for. -/
theorem subst_all_any {α : Type} {f : List TypeVar → List TypeUse → Option α} {g : Subst → α} (h : ∀ tvs tus, tvs.length = tus.length → f tvs tus = some (g (Wasm.look tvs tus))) {ds : List DefType} (small : ds.length ≤ 2 ^ 32) :
    (((List.range (ds.map DefType.toTypeUse).length).mapM fun i => (uN.mk? 32 i).bind fun c => some (TypeVar.IDX c)).bind fun tvs => f tvs (ds.map DefType.toTypeUse)) = some (g (closing ds)) := by
  rw [List.length_map, variables_eq small, Option.bind_some, h _ _ (by simp)]
  refine congrArg (fun σ => some (g σ)) (funext fun tv => ?_)
  have e : ds.map DefType.toTypeUse = (List.range ds.length).map fun i => (ds[i]?.map DefType.toTypeUse).getD (.REC 0) := by
    apply List.ext_getElem? fun i => ?_
    by_cases l : i < ds.length <;> simp [l]
  rw [e, look_variables _ _ _ fun i m => Nat.lt_of_lt_of_le (List.mem_range.mp m) small]
  cases tv with
  | REC j => rfl
  | IDX x => by_cases l : x.toNat < ds.length <;> simp [closing, l]

variable {C : Wasm.Context} {cs : List DefType} {K : Context}

theorem clos_extern (k : Closures C cs) (xt : ExternType) : Spec.clos_externtype C xt = some (closeExtern cs xt) := by
  simp only [Spec.clos_externtype, k.clos, Option.bind_eq_bind, Option.bind_some, Spec.subst_all_externtype]
  exact subst_all_any (fun _ _ => subst_externtype_eq xt) k.small

theorem clos_tag (k : Closures C cs) (tu : TagType) : Spec.clos_tagtype C tu = some (tu.subst (closing cs)) := by
  simp only [Spec.clos_tagtype, k.clos, Option.bind_eq_bind, Option.bind_some, Spec.subst_all_tagtype]
  exact subst_all_any (g := fun σ => tu.subst σ) (fun _ _ h => subst_typeuse_eq tu h) k.small

theorem clos_module (k : Closures C cs) (is es : List ExternType) : Spec.clos_moduletype C (.mk is es) = some (.mk (is.map (closeExtern cs)) (es.map (closeExtern cs))) := by
  simp only [Spec.clos_moduletype, k.clos, Option.bind_eq_bind, Option.bind_some, Spec.subst_all_moduletype]
  refine subst_all_any (g := fun σ => ModuleType.mk (is.map (·.subst σ)) (es.map (·.subst σ))) (fun tvs tus h => ?_) k.small
  have each (xts : List ExternType) : (xts.mapM fun xt => Spec.subst_externtype xt tvs tus) = some (xts.map (·.subst (Wasm.look tvs tus))) := mapM_some _ _ _ fun xt _ => subst_externtype_eq xt h
  simp only [Spec.subst_moduletype, each, Option.bind_eq_bind, Option.bind_some]

/-- Closing twice changes no more than closing once. -/
theorem use_again (r : Ready C cs) (tu : TypeUse) : (tu.subst (closing cs)).subst (closing cs) = tu.subst (closing cs) := by
  have := closing_twice (rest := []) r.valid (by simpa using r.closed)
  rw [TypeUse.subst_subst tu (closing_apart cs)]
  simpa using congrArg (tu.subst ·) this

theorem value_again (r : Ready C cs) (t : ValType) : (t.subst (closing cs)).subst (closing cs) = t.subst (closing cs) := by
  have := closing_twice (rest := []) r.valid (by simpa using r.closed)
  rw [ValType.subst_subst t (closing_apart cs)]
  simpa using congrArg (t.subst ·) this

theorem extern_again (r : Ready C cs) (xt : ExternType) : closeExtern cs (closeExtern cs xt) = closeExtern cs xt := by
  cases xt with
  | TAG tu | FUNC tu => simp only [closeExtern, ExternType.subst, use_again r]
  | GLOBAL gt => simp only [closeExtern, ExternType.subst, value_again r]
  | MEM mt => rfl
  | TABLE tt => simp only [closeExtern, ExternType.subst, heap_again r]

/-! ## What a module is as it is written -/

/-- What a module has to be as it is written: type uses are indices, heap types are abstract or indices, and there is no `BOT`, which are for the semantics alone. Instructions that only runs have stand in none. What the binary
format and the text format give is so. -/
structure AsRead (m : Module) : Prop where
  types : TypesWritten m.types
  imports : ∀ i ∈ m.imports, ExternWritten i.externtype
  tags : ∀ t ∈ m.tags, ∃ x, t.tagtype = .IDX x
  globals : ∀ g ∈ m.globals, g.globaltype.valtype.Every WrittenHeap ∧ AllWritten g.expr
  tables : ∀ t ∈ m.tables, WrittenHeap t.tabletype.reftype.heaptype ∧ AllWritten t.expr
  funcs : ∀ f ∈ m.funcs, (∀ l ∈ f.locals, WrittenVal l.valtype) ∧ AllWritten f.expr
  datas : ∀ d ∈ m.datas, ∀ x e, d.datamode = .ACTIVE x e → AllWritten e
  elems : ∀ e ∈ m.elems, WrittenHeap e.reftype.heaptype ∧ (∀ ex ∈ e.exprs, AllWritten ex) ∧ ∀ x o, e.elemmode = .ACTIVE x o → AllWritten o
  staticGlobals : ∀ g ∈ m.globals, Binary.allAreStatic g.expr = true
  staticTables : ∀ t ∈ m.tables, Binary.allAreStatic t.expr = true
  staticElems : ∀ e ∈ m.elems, (∀ ex ∈ e.exprs, Binary.allAreStatic ex = true) ∧ ∀ x o, e.elemmode = .ACTIVE x o → Binary.allAreStatic o = true

/-! ## The contexts -/

/-- The context with a module's types and nothing else, in which its imports are checked. -/
def withTypes (dts : List DefType) : Wasm.Context :=
  { TYPES := dts, TAGS := [], GLOBALS := [], MEMS := [], TABLES := [], FUNCS := [], DATAS := [], ELEMS := [], LOCALS := [], LABELS := [], RETURN := none, REFS := [], CATCHES := [], RECS := [] }

/-- The defined type at an index. -/
def typeAt (dts : List DefType) (x : TypeIdx) : DefType := dts[x.toNat]?.getD ⟨.REC [], 0⟩

/-- The closed external types of the imports. -/
def importsOf (cs : List DefType) (m : Module) : List ExternType := m.imports.map fun i => closeExtern cs i.externtype

/-- `C'` of `Module_ok`: what constant expressions see. -/
def constantContext (m : Module) (dts cs : List DefType) : Wasm.Context :=
  { withTypes dts with GLOBALS := Spec.globalsxt (importsOf cs m), FUNCS := Spec.funcsxt (importsOf cs m) ++ m.funcs.map fun f => typeAt dts f.typeidx, REFS := refsOf m }

/-- `C` of `Module_ok`: what functions, segments and exports see. -/
def wholeContext (m : Module) (dts cs : List DefType) : Wasm.Context :=
  { constantContext m dts cs with
    TAGS := Spec.tagsxt (importsOf cs m) ++ m.tags.map fun t => t.tagtype.subst (closing cs)
    GLOBALS := Spec.globalsxt (importsOf cs m) ++ m.globals.map (·.globaltype)
    MEMS := Spec.memsxt (importsOf cs m) ++ m.mems.map (·.memtype)
    TABLES := Spec.tablesxt (importsOf cs m) ++ m.tables.map (·.tabletype)
    DATAS := m.datas.map fun _ => .OK
    ELEMS := m.elems.map (·.reftype) }

/-- The external type that a context has for an index, if it has one. -/
def externAt (C : Wasm.Context) : ExternIdx → Option ExternType
  | .TAG x => C.TAGS[x.toNat]?.map .TAG
  | .GLOBAL x => C.GLOBALS[x.toNat]?.map .GLOBAL
  | .MEM x => C.MEMS[x.toNat]?.map .MEM
  | .TABLE x => C.TABLES[x.toNat]?.map .TABLE
  | .FUNC x => C.FUNCS[x.toNat]?.map fun d => .FUNC d.toTypeUse

theorem externAt_iff {x : ExternIdx} {xt : ExternType} : Spec.Externidx_ok C x xt ↔ externAt C x = some xt := by
  constructor
  · intro h; cases h with | tag h | global_ h | mem h | table h | func h => simp [externAt, h]
  · intro h
    cases x <;> (obtain ⟨_, e, rfl⟩ := Option.map_eq_some_iff.mp h) <;> first | exact .tag e | exact .global_ e | exact .mem e | exact .table e | exact .func e

def externOf (C : Wasm.Context) (x : ExternIdx) : ExternType := (externAt C x).getD (.MEM ⟨.I32, ⟨0, none⟩, none⟩)

/-- What is asked of a module: every premise of `Module_ok`, with each list that the rule leaves open given by the module itself. -/
structure Conditions (m : Module) (mt : ModuleType) (dts cs : List DefType) : Prop where
  types : Spec.Types_ok (withTypes []) m.types dts
  closures : Spec.clos_deftypes dts = some cs
  imports : ∀ i ∈ m.imports, Spec.Externtype_ok (withTypes dts) i.externtype
  tags : ∀ t ∈ m.tags, Spec.Tagtype_ok (constantContext m dts cs) t.tagtype
  globals : Spec.Globals_ok (constantContext m dts cs) m.globals (m.globals.map (·.globaltype))
  mems : ∀ mem ∈ m.mems, Spec.Memtype_ok (constantContext m dts cs) mem.memtype
  tables : ∀ t ∈ m.tables, Spec.Table_ok (constantContext m dts cs) t t.tabletype
  funcs : ∀ f ∈ m.funcs, Spec.Func_ok (wholeContext m dts cs) f (typeAt dts f.typeidx)
  datas : ∀ d ∈ m.datas, Spec.Data_ok (wholeContext m dts cs) d .OK
  elems : ∀ e ∈ m.elems, Spec.Elem_ok (wholeContext m dts cs) e e.reftype
  start : ∀ s ∈ m.start?, Spec.Start_ok (wholeContext m dts cs) s
  exports : ∀ e ∈ m.exports, Spec.Externidx_ok (wholeContext m dts cs) e.externidx (externOf (wholeContext m dts cs) e.externidx)
  names : Spec.disjoint_ (m.exports.map (·.name)) = true
  type_ : mt = .mk (importsOf cs m) (m.exports.map fun e => closeExtern cs (externOf (wholeContext m dts cs) e.externidx))

/-! ## The rule

Each of its lists of types belongs to a list of the module, element by element, and is what the elements say. -/

theorem import_iff (k : Closures C cs) {i : Import} {xt : ExternType} : Spec.Import_ok C i xt ↔ Spec.Externtype_ok C i.externtype ∧ xt = closeExtern cs i.externtype := by
  constructor
  · intro h
    cases h with
    | mk c ok => rw [clos_extern k] at c; exact ⟨ok, (Option.some.inj c).symm⟩
  · rintro ⟨ok, rfl⟩; obtain ⟨_, _, xt⟩ := i; exact .mk (clos_extern k xt) ok

theorem tag_iff (k : Closures C cs) {t : Tag} {jt : TagType} : Spec.Tag_ok C t jt ↔ Spec.Tagtype_ok C t.tagtype ∧ jt = t.tagtype.subst (closing cs) := by
  constructor
  · intro h
    cases h with
    | mk c ok => rw [clos_tag k] at c; exact ⟨ok, (Option.some.inj c).symm⟩
  · rintro ⟨ok, rfl⟩; obtain ⟨tu⟩ := t; exact .mk (clos_tag k tu) ok

theorem mem_iff {mem : Mem} {mt : MemType} : Spec.Mem_ok C mem mt ↔ Spec.Memtype_ok C mem.memtype ∧ mt = mem.memtype :=
  ⟨fun h => by cases h with | mk ok => exact ⟨ok, rfl⟩, fun ⟨ok, e⟩ => by obtain ⟨mt⟩ := mem; cases e; exact .mk ok⟩

theorem table_iff {t : Table} {tt : TableType} : Spec.Table_ok C t tt ↔ Spec.Table_ok C t t.tabletype ∧ tt = t.tabletype :=
  ⟨fun h => by cases h with | mk a b c => exact ⟨.mk a b c, rfl⟩, fun ⟨h, e⟩ => e ▸ h⟩

theorem elem_iff {e : Elem} {rt : ElemType} : Spec.Elem_ok C e rt ↔ Spec.Elem_ok C e e.reftype ∧ rt = e.reftype :=
  ⟨fun h => by cases h with | mk a b c => exact ⟨.mk a b c, rfl⟩, fun ⟨h, e⟩ => e ▸ h⟩

theorem data_iff {d : Data} {ok : DataType} : Spec.Data_ok C d ok ↔ Spec.Data_ok C d .OK ∧ ok = .OK := ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩

theorem typeAt_eq {dts : List DefType} {x : TypeIdx} {d : DefType} (e : dts[x.toNat]? = some d) : typeAt dts x = d := by rw [typeAt, e]; rfl

theorem func_iff {f : Func} {d : DefType} : Spec.Func_ok C f d ↔ Spec.Func_ok C f (typeAt C.TYPES f.typeidx) ∧ d = typeAt C.TYPES f.typeidx := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => e ▸ h⟩
  have at_ : typeAt C.TYPES f.typeidx = d := by cases h with | mk e => exact typeAt_eq e
  rw [at_]; exact ⟨h, rfl⟩

theorem export_iff {e : Export} {n : Name} {xt : ExternType} : Spec.Export_ok C e n xt ↔ Spec.Externidx_ok C e.externidx (externOf C e.externidx) ∧ (n, xt) = (e.name, externOf C e.externidx) := by
  have of {x : ExternIdx} {xt : ExternType} (h : Spec.Externidx_ok C x xt) : externOf C x = xt := by rw [externOf, externAt_iff.mp h]; rfl
  constructor
  · intro h; cases h with | mk h => exact ⟨by rw [of h]; exact h, by rw [of h]⟩
  · rintro ⟨h, e'⟩; obtain ⟨_, x⟩ := e; cases e'; exact .mk h

theorem globals_types : {gs : List Global} → {C : Wasm.Context} → {gts : List GlobalType} → Spec.Globals_ok C gs gts → gts = gs.map (·.globaltype)
  | [], _, _, h => by cases h; rfl
  | g :: gs, C, gts, h => by
    obtain ⟨gt, gts', rfl, one, rest⟩ : ∃ gt gts', gts = gt :: gts' ∧ Spec.Global_ok C g gt ∧ Spec.Globals_ok { C with GLOBALS := C.GLOBALS ++ [gt] } gs gts' := by
      generalize e : g :: gs = all at h
      cases h with
      | empty => cases e
      | cons one rest => cases e; exact ⟨_, _, rfl, one, rest⟩
    have := globals_types rest
    cases one; rw [this]; rfl

theorem closures_types {C' : Wasm.Context} (e : C'.TYPES = C.TYPES) (k : Closures C cs) : Closures C' cs := ⟨k.small, by rw [e]; exact k.clos, by rw [e]; exact k.each⟩

/-- The types behind `Types_ok` are valid, with closures, and validation has them. -/
theorem types_there {m : Module} {dts : List DefType} (w : TypesWritten m.types) (ok : Spec.Types_ok (withTypes []) m.types dts) :
    ∃ cs ts shapes, addAllTypes {} m.types = .ok { types := ts, shapes := shapes } ∧ Stands (withTypes dts) cs { types := ts, shapes := shapes } := by
  have start : Shaped (withTypes []) [] {} := ⟨typed_empty rfl rfl, rfl, fun x => by simp, rfl, fun x d f us ct e => by simp [withTypes] at e⟩
  obtain ⟨cs, ts, shapes, run, s⟩ := (addAllTypes_ok m.types start w).2 dts ok
  have same : { withTypes [] with TYPES := (withTypes []).TYPES ++ dts } = withTypes dts := rfl
  rw [same] at s
  exact ⟨cs, ts, shapes, run, stands_types s rfl rfl⟩

theorem refs_of {m : Module} (w : AsRead m) : Spec.funcidx_nonfuncs (.mk m.globals m.mems m.tables m.elems m.exports) = some (refsOf m) := by
  obtain ⟨refs, e⟩ := refs_there (ms := m.mems) (xs := m.exports) w.staticGlobals w.staticTables w.staticElems
  rw [refsOf, e]; rfl

/-- spec 016 FR16: `Module_ok` is these conditions. -/
theorem module_ok_iff {m : Module} {mt : ModuleType} (w : AsRead m) : Spec.Module_ok m mt ↔ ∃ dts cs, Conditions m mt dts cs := by
  constructor
  · intro h
    cases h with
    | @mk types imports tags globals mems tables funcs datas elems start? exports C xt_Is xt_Es dts C' jts gts mts tts fts oks rts nms jt_Is mt_Is tt_Is gt_Is dt_Is xs _ closed types_ok li i lt t g lm me lb b lf f ld d le e st ln lx ex names eC eC' refs e₁ e₂ e₃ e₄ e₅ =>
      obtain ⟨cs, _, _, _, s⟩ := types_there w.types types_ok
      have k := s.ready.closed
      have rs : refsOf ⟨types, imports, tags, globals, mems, tables, funcs, datas, elems, start?, exports⟩ = xs := by rw [refsOf, refs]; rfl
      have T' : C'.TYPES = dts := by rw [eC']
      have T : C.TYPES = dts := by rw [eC]; exact T'
      have k' : Closures C' cs := closures_types (C := withTypes dts) T' k
      obtain ⟨i', rfl⟩ := (zip_each fun (a : Import) _ b => import_iff k (i := a) (xt := b)).mp ⟨li, i⟩
      obtain ⟨t', rfl⟩ := (zip_each' fun (a : Tag) _ b => tag_iff k' (t := a) (jt := b)).mp ⟨lt, t⟩
      obtain ⟨me', rfl⟩ := (zip_each fun (a : Mem) _ b => mem_iff (C := C') (mem := a) (mt := b)).mp ⟨lm, me⟩
      obtain ⟨b', rfl⟩ := (zip_each fun (a : Table) _ b => table_iff (C := C') (t := a) (tt := b)).mp ⟨lb, b⟩
      obtain ⟨f', rfl⟩ := (zip_each' fun (a : Func) _ b => func_iff (C := C) (f := a) (d := b)).mp ⟨lf, f⟩
      obtain ⟨d', rfl⟩ := (zip_each fun (a : Data) _ b => data_iff (C := C) (d := a) (ok := b)).mp ⟨ld, d⟩
      obtain ⟨e', rfl⟩ := (zip_each fun (a : Elem) _ b => elem_iff (C := C) (e := a) (rt := b)).mp ⟨le, e⟩
      obtain rfl := globals_types g
      have lz : exports.length = (nms.zip xt_Es).length := by simp [List.length_zip]; omega
      obtain ⟨ex', both⟩ := (zip_each fun (a : Export) _ (b : Name × ExternType) => export_iff (C := C) (e := a) (n := b.1) (xt := b.2)).mp ⟨lz, fun a b m => ex a b.1 b.2 m⟩
      have nm : nms = exports.map (·.name) := by
        have := congrArg (List.map Prod.fst) both
        rwa [List.map_fst_zip (by omega), List.map_map] at this
      have xe : xt_Es = exports.map fun e => externOf C e.externidx := by
        have := congrArg (List.map Prod.snd) both
        rwa [List.map_snd_zip (by omega), List.map_map] at this
      subst nm; subst xe; subst e₁; subst e₂; subst e₃; subst e₄; subst e₅; subst rs
      rw [T] at f' eC'
      have eC' : C' = constantContext ⟨types, imports, tags, globals, mems, tables, funcs, datas, elems, start?, exports⟩ dts cs := eC'
      subst eC'
      have eC : C = wholeContext ⟨types, imports, tags, globals, mems, tables, funcs, datas, elems, start?, exports⟩ dts cs := eC.trans (by
        simp only [wholeContext, constantContext, withTypes, importsOf, List.nil_append])
      subst eC
      have k'' : Closures (wholeContext ⟨types, imports, tags, globals, mems, tables, funcs, datas, elems, start?, exports⟩ dts cs) cs := closures_types (C := withTypes dts) rfl k
      rw [clos_module k''] at closed
      refine ⟨dts, cs, types_ok, k.clos, i', t', g, me', b', f', d', e', st, ex', names, (Option.some.inj closed).symm.trans ?_⟩
      have is : (imports.map fun a => closeExtern cs a.externtype).map (closeExtern cs) = imports.map fun a => closeExtern cs a.externtype := by
        rw [List.map_map]; exact List.map_congr_left fun i _ => extern_again s.ready i.externtype
      rw [is, List.map_map]; rfl
  · rintro ⟨dts, cs, c⟩
    obtain ⟨cs', _, _, _, s⟩ := types_there w.types c.types
    have k := s.ready.closed
    obtain rfl : cs = cs' := Option.some.inj (c.closures.symm.trans k.clos)
    have k' : Closures (constantContext m dts cs) cs := closures_types (C := withTypes dts) rfl k
    have k'' : Closures (wholeContext m dts cs) cs := closures_types (C := withTypes dts) rfl k
    have refs := refs_of w
    obtain ⟨li, i⟩ := (zip_each fun (a : Import) _ b => import_iff k (i := a) (xt := b)).mpr ⟨c.imports, rfl⟩
    obtain ⟨lt, t⟩ := (zip_each' fun (a : Tag) _ b => tag_iff k' (t := a) (jt := b)).mpr ⟨c.tags, rfl⟩
    obtain ⟨lm, me⟩ := (zip_each fun (a : Mem) _ b => mem_iff (C := constantContext m dts cs) (mem := a) (mt := b)).mpr ⟨c.mems, rfl⟩
    obtain ⟨lb, b⟩ := (zip_each fun (a : Table) _ b => table_iff (C := constantContext m dts cs) (t := a) (tt := b)).mpr ⟨c.tables, rfl⟩
    obtain ⟨lf, f⟩ := (zip_each' fun (a : Func) _ b => func_iff (C := wholeContext m dts cs) (f := a) (d := b)).mpr ⟨c.funcs, rfl⟩
    obtain ⟨ld, d⟩ := (zip_each fun (a : Data) _ b => data_iff (C := wholeContext m dts cs) (d := a) (ok := b)).mpr ⟨c.datas, rfl⟩
    obtain ⟨le, e⟩ := (zip_each fun (a : Elem) _ b => elem_iff (C := wholeContext m dts cs) (e := a) (rt := b)).mpr ⟨c.elems, rfl⟩
    obtain ⟨lx, ex⟩ := (zip_each fun (a : Export) _ (b : Name × ExternType) => export_iff (C := wholeContext m dts cs) (e := a) (n := b.1) (xt := b.2)).mpr ⟨c.exports, rfl⟩
    have rule := @Spec.Module_ok.mk m.types m.imports m.tags m.globals m.mems m.tables m.funcs m.datas m.elems m.start? m.exports (wholeContext m dts cs) (importsOf cs m) (m.exports.map fun e => externOf (wholeContext m dts cs) e.externidx) dts
      (constantContext m dts cs) (m.tags.map fun t => t.tagtype.subst (closing cs)) (m.globals.map (·.globaltype)) (m.mems.map (·.memtype)) (m.tables.map (·.tabletype)) (m.funcs.map fun f => typeAt dts f.typeidx)
      (m.datas.map fun _ => .OK) (m.elems.map (·.reftype)) (m.exports.map (·.name)) (Spec.tagsxt (importsOf cs m)) (Spec.memsxt (importsOf cs m)) (Spec.tablesxt (importsOf cs m)) (Spec.globalsxt (importsOf cs m)) (Spec.funcsxt (importsOf cs m)) (refsOf m) mt
    refine rule ?_ c.types li i lt t c.globals lm me lb b lf f ld d le e c.start (by simp) (by simp) (fun a n xt mem => ex a (n, xt) ?_) c.names ?_ ?_ refs rfl rfl rfl rfl rfl
    · rw [clos_module k'', c.type_]
      have is : (importsOf cs m).map (closeExtern cs) = importsOf cs m := by rw [importsOf, List.map_map]; exact List.map_congr_left fun i _ => extern_again s.ready i.externtype
      rw [is, List.map_map]; rfl
    · rw [← List.zip_map']; exact mem
    · simp only [wholeContext, constantContext, withTypes, importsOf, List.nil_append]
    · rfl

/-! ## The algorithm -/

section
variable {m : Module} {dts cs : List DefType}

/-- The functions that a module defines, with what they take and give. -/
theorem funcTypes_ok {K : Context} (s : Stands (withTypes dts) cs K) {fs : List Func} :
    (∀ funcs, funcTypes K fs = .ok funcs → ∀ f ∈ fs, ∃ d ts us, dts[f.typeidx.toNat]? = some d ∧ Parts (withTypes dts) cs d ts us) ∧
      ((∀ f ∈ fs, ∃ d ts us, dts[f.typeidx.toNat]? = some d ∧ Parts (withTypes dts) cs d ts us) →
        ∃ funcs, funcTypes K fs = .ok funcs ∧ FuncsStand (withTypes dts) cs (fs.map fun f => typeAt dts f.typeidx) funcs.toArray) := by
  have run (f : Func) (r : DefType × List ValType × List ValType) : (functype K f.typeidx >>= fun (ts, us) => look "type" K.types f.typeidx >>= fun d => pure (d, ts, us)) = .ok r ↔
      ∃ d ts us, dts[f.typeidx.toNat]? = some d ∧ Parts (withTypes dts) cs d ts us ∧ r = (d.subst (closing cs), ts.map (close cs), us.map (close cs)) := by
    simp only [do_ok]
    constructor
    · rintro ⟨⟨_, _⟩, h₁, _, h₂, h₃⟩
      obtain ⟨d, ts, us, t, p, rfl, rfl⟩ := (functype_ok s).mp h₁
      obtain ⟨d', t', rfl⟩ := s.type.mp h₂
      cases t.symm.trans t'
      exact ⟨d, ts, us, t, p, (pure_ok.mp h₃)⟩
    · rintro ⟨d, ts, us, t, p, rfl⟩
      exact ⟨_, (functype_ok s).mpr ⟨d, ts, us, t, p, rfl, rfl⟩, _, s.type.mpr ⟨d, t, rfl⟩, rfl⟩
  have each (funcs : List (DefType × List ValType × List ValType)) : funcTypes K fs = .ok funcs ↔ fs.length = funcs.length ∧ ∀ f r, (f, r) ∈ fs.zip funcs →
      ∃ d ts us, dts[f.typeidx.toNat]? = some d ∧ Parts (withTypes dts) cs d ts us ∧ r = (d.subst (closing cs), ts.map (close cs), us.map (close cs)) :=
    mapM_ok.trans (and_congr_right fun _ => forall_congr' fun f => forall_congr' fun r => forall_congr' fun _ => run f r)
  constructor
  · intro funcs h f mem
    obtain ⟨l, h⟩ := (each funcs).mp h
    obtain ⟨i, e⟩ := List.mem_iff_getElem?.mp mem
    have li : i < funcs.length := by rw [← l]; exact (List.getElem?_eq_some_iff.mp e).1
    obtain ⟨d, ts, us, t, p, _⟩ := h f funcs[i] (List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨e, List.getElem?_eq_getElem li⟩⟩)
    exact ⟨d, ts, us, t, p⟩
  · intro h
    obtain ⟨funcs, e⟩ : ∃ funcs, funcTypes K fs = .ok funcs := by
      unfold funcTypes
      clear each
      induction fs with
      | nil => exact ⟨[], rfl⟩
      | cons f fs ih =>
        obtain ⟨d, ts, us, t, p⟩ := h f (by simp)
        obtain ⟨funcs, e⟩ := ih fun f m => h f (by simp [m])
        exact ⟨_, by rw [List.mapM_cons]; exact do_ok.mpr ⟨_, (run f _).mpr ⟨d, ts, us, t, p, rfl⟩, do_ok.mpr ⟨funcs, e, rfl⟩⟩⟩
    refine ⟨funcs, e, ?_⟩
    obtain ⟨l, h⟩ := (each funcs).mp e
    refine ⟨by simp [l], fun i d e₀ => ?_⟩
    rw [List.getElem?_map] at e₀
    obtain ⟨f, e₁, rfl⟩ := Option.map_eq_some_iff.mp e₀
    have li : i < funcs.length := by rw [← l]; exact (List.getElem?_eq_some_iff.mp e₁).1
    have e' : funcs[i]? = some funcs[i] := List.getElem?_eq_getElem li
    obtain ⟨d, ts, us, t, p, r⟩ := h f funcs[i] (List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨e₁, e'⟩⟩)
    rw [typeAt_eq t]
    exact ⟨good_def s.ready t, ts, us, p.expand, p.params, p.results, by rw [List.getElem?_toArray, e', r]⟩

/-- The contexts of a module have the same types, and no recursive ones around. -/
theorem same_types {C C' : Wasm.Context} (t : C.TYPES = C'.TYPES) (r : C.RECS = C'.RECS) : SameTypes C C' := ⟨t, r⟩

/-- The types of the tags that a module defines. -/
theorem tagTypes_ok {C : Wasm.Context} {K : Context} (s : Stands C cs K) {ts : List Tag} (w : ∀ t ∈ ts, ∃ x, t.tagtype = .IDX x) :
    (∀ tags, ts.mapM (fun t => tagtype K t.tagtype) = .ok tags → ∀ t ∈ ts, Spec.Tagtype_ok C t.tagtype) ∧
      ((∀ t ∈ ts, Spec.Tagtype_ok C t.tagtype) → ∃ tags, ts.mapM (fun t => tagtype K t.tagtype) = .ok tags ∧ TagsStand C cs (ts.map fun t => t.tagtype.subst (closing cs)) (tags.map (·.2)).toArray ∧
        (tags.map (·.1)).map DefType.toTypeUse = ts.map fun t => t.tagtype.subst (closing cs)) := by
  have r := s.ready
  induction ts with
  | nil => exact ⟨fun _ _ _ m => (by cases m), fun _ => ⟨[], rfl, ⟨rfl, fun x tu e => by simp at e⟩, rfl⟩⟩
  | cons t ts ih =>
    obtain ⟨sound, complete⟩ := ih fun t m => w t (by simp [m])
    obtain ⟨x, e⟩ := w t (by simp)
    constructor
    · intro tags h t' m
      rw [List.mapM_cons] at h
      obtain ⟨⟨_, _⟩, h₁, h⟩ := do_ok.mp h
      obtain ⟨tags', h₂, _⟩ := do_ok.mp h
      rcases List.mem_cons.mp m with rfl | m
      · rw [e] at h₁ ⊢; obtain ⟨_, _, ok, _⟩ := (tagtype_iff s).mp h₁; exact ok
      · exact sound _ h₂ t' m
    · intro h
      have ok := h t (by simp)
      rw [e] at ok
      obtain ⟨d, us, at_, p⟩ := tag_parts s ok
      obtain ⟨tags, h₂, st, names⟩ := complete fun t m => h t (by simp [m])
      have c : TypeUse.subst (.IDX x) (closing cs) = (d.subst (closing cs)).toTypeUse := closing_index r.closed at_
      have pc := parts_closed r p
      refine ⟨(d.subst (closing cs), us.map (close cs)) :: tags, ?_, ?_, ?_⟩
      · rw [List.mapM_cons]; exact do_ok.mpr ⟨_, by rw [e]; exact (tagtype_iff s).mpr ⟨d, us, ok, at_, p, rfl, rfl⟩, do_ok.mpr ⟨tags, h₂, rfl⟩⟩
      · refine ⟨by simpa using st.1, fun i tu e' => ?_⟩
        cases i with
        | zero =>
          obtain rfl : t.tagtype.subst (closing cs) = tu := by simpa using e'
          rw [e, c]
          exact ⟨_, _, use_as _, pc.expand, pc.params, by rw [close_all_twice r p.params]; rfl⟩
        | succ i => have := st.2 i tu (by simpa using e'); simpa only [List.getElem?_toArray, List.map_cons, List.getElem?_cons_succ] using this
      · rw [List.map_cons, List.map_cons, List.map_cons, names, e, c]

/-- What `define` asks of a module: what it defines is valid in the context of constant expressions. -/
structure Defined (C : Wasm.Context) (m : Module) : Prop where
  tags : ∀ t ∈ m.tags, Spec.Tagtype_ok C t.tagtype
  globals : Spec.Globals_ok C m.globals (m.globals.map (·.globaltype))
  mems : ∀ mem ∈ m.mems, Spec.Memtype_ok C mem.memtype
  tables : ∀ t ∈ m.tables, Spec.Table_ok C t t.tabletype
  elems : ∀ e ∈ m.elems, Spec.Reftype_ok C e.reftype

/-- The context of everything, from that of constant expressions. -/
theorem define_ok {K' K₁ : Context} (w : AsRead m) (s : Stands (constantContext m dts cs) cs K') (s₁ : Stands (importSpec (withTypes dts) (importsOf cs m)) cs K₁) :
    (∀ r, define K' K₁ m = .ok r → Defined (constantContext m dts cs) m) ∧
      (Defined (constantContext m dts cs) m → ∃ K tags, define K' K₁ m = .ok (K, tags) ∧ Stands (wholeContext m dts cs) cs K ∧ tags.map DefType.toTypeUse = m.tags.map fun t => t.tagtype.subst (closing cs)) := by
  have r := s.ready
  obtain ⟨tagSound, tagComplete⟩ := tagTypes_ok s w.tags
  obtain ⟨globalSound, globalComplete⟩ := addGlobals_ok m.globals s rfl w.globals
  have mems_ {mems : List MemType} : m.mems.mapM (fun mem => memtype mem.memtype) = .ok mems ↔ (∀ mem ∈ m.mems, Spec.Memtype_ok (constantContext m dts cs) mem.memtype) ∧ mems = m.mems.map (·.memtype) := mapM_each fun mem _ mt => memtype_ok
  have tables_ {tables : List TableType} : m.tables.mapM (table K') = .ok tables ↔ (∀ t ∈ m.tables, Spec.Table_ok (constantContext m dts cs) t t.tabletype) ∧ tables = m.tables.map fun t => closeTable cs t.tabletype :=
    mapM_each fun t mem _ => table_ok s rfl (w.tables t mem)
  have elems_ {elems : List RefType} : m.elems.mapM (fun e => reftype K' e.reftype) = .ok elems ↔ (∀ e ∈ m.elems, Spec.Reftype_ok (constantContext m dts cs) e.reftype) ∧
      elems = m.elems.map fun e => .REF e.reftype.null? (e.reftype.heaptype.subst (closing cs)) := mapM_each fun e mem _ => reftype_eq s (w.elems e mem).1.1
  constructor
  · intro res h
    unfold define at h
    simp only [do_ok] at h
    obtain ⟨tags, h₁, all, h₂, mems, h₃, tables, h₄, elems, h₅, _⟩ := h
    obtain ⟨gts, ok⟩ := globalSound all h₂
    exact ⟨tagSound tags h₁, globals_types ok ▸ ok, (mems_.mp h₃).1, (tables_.mp h₄).1, (elems_.mp h₅).1⟩
  · rintro ⟨tg, gl, me, tb, el⟩
    obtain ⟨tags, h₁, st, names⟩ := tagComplete tg
    obtain ⟨all, h₂, sg, globals, rfl⟩ := globalComplete _ gl
    refine ⟨_, _, by unfold define; simp only [do_ok]; exact ⟨tags, h₁, _, h₂, _, mems_.mpr ⟨me, rfl⟩, _, tables_.mpr ⟨tb, rfl⟩, _, elems_.mpr ⟨el, rfl⟩, rfl⟩, ?_, names⟩
    have same₁ : SameTypes (constantContext m dts cs) (importSpec (withTypes dts) (importsOf cs m)) := ⟨rfl, rfl⟩
    have same₂ : SameTypes (constantContext m dts cs) { constantContext m dts cs with GLOBALS := (constantContext m dts cs).GLOBALS ++ m.globals.map (·.globaltype) } := ⟨rfl, rfl⟩
    refine s.spaces (TAGS := Spec.tagsxt (importsOf cs m) ++ m.tags.map fun t => t.tagtype.subst (closing cs)) ((s₁.tags_.congr same₁).append st) (sg.globals_.congr same₂) ?_
      (TABLES := Spec.tablesxt (importsOf cs m) ++ m.tables.map (·.tabletype)) ((s₁.tables_.congr same₁).append ⟨by simp [closeTable, Function.comp_def], fun tt mem => ?_⟩) s.funcs_ ?_ ⟨by simp [Function.comp_def], fun rt mem => ?_⟩ s.refs
    · rw [s₁.mems]; simp [importSpec, withTypes]
    · obtain ⟨t, mt, rfl⟩ := List.mem_map.mp mem
      have ok := tb t mt
      cases ok with
      | mk ok => cases ok with | mk _ _ ok => exact good_written r (w.tables _ mt).1.1 (ref_ok'.mp ok)
    · simp
    · obtain ⟨e, me, rfl⟩ := List.mem_map.mp mem
      exact good_written r (w.elems e me).1.1 (ref_ok'.mp (el e me))

/-- What `bodies` asks of a module: functions, segments and the start function are valid in the context of everything. -/
structure Filled (C : Wasm.Context) (m : Module) : Prop where
  funcs : ∀ f ∈ m.funcs, Spec.Func_ok C f (typeAt C.TYPES f.typeidx)
  datas : ∀ d ∈ m.datas, Spec.Data_ok C d .OK
  elems : ∀ e ∈ m.elems, Spec.Elem_ok C e e.reftype
  start : ∀ s ∈ m.start?, Spec.Start_ok C s

theorem bodies_ok {C : Wasm.Context} {K : Context} (w : AsRead m) (s : Stands C cs K) (loc : C.LOCALS = []) (lab : C.LABELS = []) (ret : C.RETURN = none) : bodies K m = .ok () ↔ Filled C m := by
  have run : bodies K m = (m.funcs.forM (function K) >>= fun _ => m.datas.forM (dataSegment K) >>= fun _ => m.elems.forM (elemSegment K) >>= fun _ => match m.start? with | some s => startFunction K s | none => pure ()) := rfl
  have fs : m.funcs.forM (function K) = .ok () ↔ ∀ f ∈ m.funcs, Spec.Func_ok C f (typeAt C.TYPES f.typeidx) := by
    rw [forM_ok]
    refine forall_congr' fun f => forall_congr' fun mem => (function_ok s loc lab ret (w.funcs f mem).1 (w.funcs f mem).2).trans ?_
    exact ⟨fun ⟨d, _, h⟩ => (func_iff.mp h).1, fun h => ⟨_, by cases h with | mk e => rw [typeAt_eq e]; exact e, h⟩⟩
  have ds : m.datas.forM (dataSegment K) = .ok () ↔ ∀ d ∈ m.datas, Spec.Data_ok C d .OK := by
    rw [forM_ok]; exact forall_congr' fun d => forall_congr' fun mem => dataSegment_ok s loc (w.datas d mem)
  have es : m.elems.forM (elemSegment K) = .ok () ↔ ∀ e ∈ m.elems, Spec.Elem_ok C e e.reftype := by
    rw [forM_ok]; exact forall_congr' fun e => forall_congr' fun mem => elemSegment_ok s loc (w.elems e mem).1 (w.elems e mem).2.1 (w.elems e mem).2.2
  have st : (match m.start? with | some s => startFunction K s | none => pure ()) = .ok () ↔ ∀ s ∈ m.start?, Spec.Start_ok C s := by
    cases m.start? with
    | none => exact ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
    | some x => exact (startFunction_ok s).trans ⟨fun h _ e => (by cases e; exact h), fun h => h x rfl⟩
  rw [run]
  simp only [do_ok, fs, ds, es, st]
  exact ⟨fun ⟨_, a, _, b, _, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨(), a, (), b, (), c, d⟩⟩

/-- The names and types of the exports. -/
theorem exports_ok {C : Wasm.Context} {K : Context} (s : Stands C cs K) {tags : Array DefType} (ht : C.TAGS.map (·.subst (closing cs)) = tags.toList.map DefType.toTypeUse) {es : List Export} {xts : List ExternType} :
    es.mapM (fun e => exportType K tags e.externidx) = .ok xts ↔ (∀ e ∈ es, Spec.Externidx_ok C e.externidx (externOf C e.externidx)) ∧ xts = es.map fun e => closeExtern cs (externOf C e.externidx) := by
  refine mapM_each fun e _ xt => (exportType_ok s ht).trans ?_
  constructor
  · rintro ⟨xt, h, rfl⟩
    have : externOf C e.externidx = xt := by rw [externOf, externAt_iff.mp h]; rfl
    rw [this]; exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨_, h, rfl⟩

/-- The defined types of imported tags are those that the rules have in the context. -/
theorem importedTags_eq (k : Closures (withTypes dts) cs) {is : List Import} (w : ∀ i ∈ is, ExternWritten i.externtype) (ok : ∀ i ∈ is, Spec.Externtype_ok (withTypes dts) i.externtype) :
    (importedTags (is.map fun i => closeExtern cs i.externtype).toArray).toList.map DefType.toTypeUse = Spec.tagsxt (is.map fun i => closeExtern cs i.externtype) := by
  have run (xts : List ExternType) : (importedTags xts.toArray).toList = xts.filterMap tagOf := by simp [importedTags]
  rw [run]
  induction is with
  | nil => rfl
  | cons i is ih =>
    have rest := ih (fun i m => w i (by simp [m])) fun i m => ok i (by simp [m])
    have wi := w i (by simp)
    have oki := ok i (by simp)
    rw [List.map_cons]
    cases e : i.externtype with
    | TAG tu =>
      rw [e] at wi oki
      obtain ⟨x, rfl⟩ := wi
      cases oki with
      | tag h => cases h with
        | mk a b =>
          obtain ⟨d, t, _⟩ := index_expands.mp ⟨a, b⟩
          have c : closeExtern cs (.TAG (.IDX x)) = .TAG (d.subst (closing cs)).toTypeUse := by rw [closeExtern, ExternType.subst]; exact congrArg ExternType.TAG (closing_index k t)
          rw [c, List.filterMap_cons]
          simp only [tagOf, use_as, List.map_cons, Spec.tagsxt, List.singleton_append, rest]
    | GLOBAL | MEM | TABLE | FUNC => simpa only [closeExtern, ExternType.subst, List.filterMap_cons, tagOf, Spec.tagsxt] using rest

end

theorem validate_run (m : Module) : validate m = (addAllTypes {} m.types >>= fun types => addImports types #[] m.imports >>= fun (imported, imports) => funcTypes types m.funcs >>= fun funcs =>
    define { types with globals := imported.globals, funcs := imported.funcs ++ funcs.toArray, refs := Std.HashSet.ofList ((refsOf m).map (·.toNat)) } imported m >>= fun (C, tags) => bodies C m >>= fun _ =>
    m.exports.mapM (fun e => exportType C (importedTags imports ++ tags.toArray) e.externidx) >>= fun exports => match repeated {} m.exports with
    | some name => throw (.exported name)
    | none => pure (.mk imports.toList exports)) := by
  unfold validate surroundings
  simp only [bind_assoc, pure_bind]
  rfl

/-- The tags among external types that are closed are so. -/
theorem tags_closed {cs : List DefType} : {xts : List ExternType} → (∀ xt ∈ xts, closeExtern cs xt = xt) → (Spec.tagsxt xts).map (·.subst (closing cs)) = Spec.tagsxt xts
  | [], _ => rfl
  | xt :: xts, h => by
    have rest := tags_closed (xts := xts) fun xt m => h xt (by simp [m])
    have one := h xt (by simp)
    cases xt with
    | TAG tu =>
      have one : tu.subst (closing cs) = tu := by simpa [closeExtern, ExternType.subst] using one
      simp only [Spec.tagsxt, List.singleton_append, List.map_cons, one, rest]
    | GLOBAL | MEM | TABLE | FUNC => exact rest

/-- spec 016 FR16: **validation accepts exactly the valid modules, with their types**: for a module as it is read, what `validate` answers is the type that the rules derive, and it answers one where they derive one. -/
theorem validate_iff {m : Module} {mt : ModuleType} (w : AsRead m) : validate m = .ok mt ↔ Spec.Module_ok m mt := by
  rw [module_ok_iff w, validate_run]
  have start : Shaped (withTypes []) [] {} := ⟨typed_empty rfl rfl, rfl, fun x => by simp, rfl, fun x d f us ct e => by simp [withTypes] at e⟩
  have refsHere : ∀ (C : Wasm.Context), C.REFS = refsOf m → ∀ x : Idx, (Std.HashSet.ofList ((refsOf m).map (·.toNat))).contains x.toNat = true ↔ x ∈ C.REFS := fun C e x => by
    rw [e]
    simp only [Std.HashSet.contains_ofList, List.contains_eq_mem, List.mem_map, decide_eq_true_eq]
    exact ⟨fun ⟨y, mem, e⟩ => (BitVec.eq_of_toNat_eq e : y = x) ▸ mem, fun mem => ⟨x, mem, rfl⟩⟩
  -- the context of constant expressions, as soon as types, imports and the types of functions are there
  have constants {dts cs : List DefType} {K K₁ : Context} {funcs : List (DefType × List ValType × List ValType)} (s : Stands (withTypes dts) cs K) (s₁ : Stands (importSpec (withTypes dts) (importsOf cs m)) cs K₁)
      (fs : FuncsStand (withTypes dts) cs (m.funcs.map fun f => typeAt dts f.typeidx) funcs.toArray) :
      Stands (constantContext m dts cs) cs { K with globals := K₁.globals, funcs := K₁.funcs ++ funcs.toArray, refs := Std.HashSet.ofList ((refsOf m).map (·.toNat)) } := by
    have same : SameTypes (withTypes dts) (importSpec (withTypes dts) (importsOf cs m)) := ⟨rfl, rfl⟩
    exact s.spaces (GLOBALS := Spec.globalsxt (importsOf cs m)) s.tags_ (by simpa [importSpec, withTypes] using s₁.globals_.congr same) s.mems s.tables_
      (FUNCS := Spec.funcsxt (importsOf cs m) ++ m.funcs.map fun f => typeAt dts f.typeidx) (FuncsStand.append (by simpa [importSpec, withTypes] using s₁.funcs_.congr same) fs) s.datas s.elems_ (refsHere { withTypes dts with REFS := refsOf m } rfl)
  -- what validation has for the tags
  have tagsHere {dts cs : List DefType} {tags : List DefType} (k : Closures (withTypes dts) cs) (r : Ready (withTypes dts) cs) (ok : ∀ i ∈ m.imports, Spec.Externtype_ok (withTypes dts) i.externtype)
      (names : tags.map DefType.toTypeUse = m.tags.map fun t => t.tagtype.subst (closing cs)) :
      (wholeContext m dts cs).TAGS.map (·.subst (closing cs)) = (importedTags (importsOf cs m).toArray ++ tags.toArray).toList.map DefType.toTypeUse := by
    have a := importedTags_eq k w.imports ok
    have closed : (Spec.tagsxt (importsOf cs m)).map (·.subst (closing cs)) = Spec.tagsxt (importsOf cs m) :=
      tags_closed fun xt mem => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem; exact extern_again r i.externtype
    have a : (importedTags (importsOf cs m).toArray).toList.map DefType.toTypeUse = Spec.tagsxt (importsOf cs m) := a
    show (Spec.tagsxt (importsOf cs m) ++ m.tags.map fun t => t.tagtype.subst (closing cs)).map (·.subst (closing cs)) = _
    rw [List.map_append, closed, Array.toList_append, List.map_append, a, names, List.map_map]
    exact congrArg (_ ++ ·) (List.map_congr_left fun t _ => use_again r t.tagtype)
  constructor
  · intro h
    simp only [do_ok] at h
    obtain ⟨K, h₁, ⟨K₁, imports⟩, h₂, funcs, h₃, ⟨K₂, tags⟩, h₄, _, h₅, exports, h₆, h₇⟩ := h
    obtain ⟨dts, types⟩ := (addAllTypes_ok m.types start w.types).1 K h₁
    obtain ⟨cs, ts, shapes, e, s⟩ := types_there w.types types
    cases h₁.symm.trans e
    have importsOk := (addImports_ok m.imports s w.imports #[]).1 _ _ h₂
    obtain ⟨_, e, s₁⟩ := (addImports_ok m.imports s w.imports #[]).2 importsOk
    cases h₂.symm.trans e
    obtain ⟨_, e, fs⟩ := (funcTypes_ok s).2 ((funcTypes_ok s).1 funcs h₃)
    cases h₃.symm.trans e
    have s' := constants s s₁ fs
    have d := (define_ok w s' s₁).1 _ h₄
    obtain ⟨_, _, e, sw, names⟩ := (define_ok w s' s₁).2 d
    cases h₄.symm.trans e
    have b := (bodies_ok w sw rfl rfl rfl).mp h₅
    have i : #[] ++ (m.imports.map fun i => closeExtern cs i.externtype).toArray = (importsOf cs m).toArray := by simp [importsOf]
    rw [i] at h₆ h₇
    obtain ⟨ex, rfl⟩ := (exports_ok sw (tagsHere s.ready.closed s.ready importsOk names)).mp h₆
    cases rep : repeated {} m.exports with
    | some n => rw [rep] at h₇; exact (throw_ok.mp h₇).elim
    | none =>
      rw [rep] at h₇
      exact ⟨dts, cs, types, s.ready.closed.clos, importsOk, d.tags, d.globals, d.mems, d.tables, b.funcs, b.datas, b.elems, b.start, ex, (repeated_none.mp rep).2, by simpa using pure_ok.mp h₇⟩
  · rintro ⟨dts, cs, c⟩
    obtain ⟨cs', ts, shapes, e₁, s⟩ := types_there w.types c.types
    obtain rfl : cs = cs' := Option.some.inj (c.closures.symm.trans s.ready.closed.clos)
    obtain ⟨K₁, e₂, s₁⟩ := (addImports_ok m.imports s w.imports #[]).2 c.imports
    have i : #[] ++ (m.imports.map fun i => closeExtern cs i.externtype).toArray = (importsOf cs m).toArray := by simp [importsOf]
    rw [i] at e₂
    have parts : ∀ f ∈ m.funcs, ∃ d ts us, dts[f.typeidx.toNat]? = some d ∧ Parts (withTypes dts) cs d ts us := fun f mem => by
      have h := c.funcs f mem
      cases h with | mk t ex => exact ⟨_, _, _, t, parts_of s (C := withTypes dts) t ex⟩
    obtain ⟨funcs, e₃, fs⟩ := (funcTypes_ok s).2 parts
    have s' := constants s s₁ fs
    have el : ∀ e ∈ m.elems, Spec.Reftype_ok (constantContext m dts cs) e.reftype := fun e mem => by
      have h := c.elems e mem
      have same : SameTypes (constantContext m dts cs) (wholeContext m dts cs) := ⟨rfl, rfl⟩
      cases h with | mk ok => exact ref_ok'.mpr (heaptype_ok_grows (ref_ok'.mp ok) _ same.grows)
    obtain ⟨K₂, tags, e₄, sw, names⟩ := (define_ok w s' s₁).2 ⟨c.tags, c.globals, c.mems, c.tables, el⟩
    simp only [do_ok]
    refine ⟨_, e₁, _, e₂, funcs, e₃, _, e₄, (), (bodies_ok w sw rfl rfl rfl).mpr ⟨c.funcs, c.datas, c.elems, c.start⟩, _, (exports_ok sw (tagsHere s.ready.closed s.ready c.imports names)).mpr ⟨c.exports, rfl⟩, ?_⟩
    rw [repeated_none.mpr ⟨fun e _ => by simp, c.names⟩, c.type_]
    rfl

end Wasm.Validation
