import Wasm.Validation.Instructions

/-!
# Validation of modules

In the order of `Module_ok`: types, imports, then everything that is defined. A global sees the globals before it, a table only those that are imported, and all others see everything (spec 016 FR16).
-/

namespace Wasm.Validation

open Types

/-- `Global_ok`, one after the other. -/
def addGlobal (C : Context) (g : Global) : V Context := do
  let gt ← globaltype C g.globaltype
  constantExpr C g.expr gt.valtype
  pure { C with globals := C.globals.push gt }

/-- `Table_ok` -/
def table (C : Context) (t : Table) : V TableType := do
  let tt ← tabletype C t.tabletype
  constantExpr C t.expr tt.reftype.toValType
  pure tt

/-- `Func_ok` -/
def function (C : Context) (f : Func) : V Unit := do
  let (ts, us) ← functype C f.typeidx
  let more ← f.locals.mapM fun l => valtype C l.valtype
  let C := { C with locals := (ts ++ more).toArray, labels := [us], results := some us }
  expr C f.expr us (ts.map (fun _ => true) ++ more.map defaultable).toArray

/-- `Data_ok` -/
def dataSegment (C : Context) (d : Data) : V Unit := match d.datamode with
  | .PASSIVE => pure ()
  | .ACTIVE x e => do constantExpr C e (← look "memory" C.mems x).addrtype.toValType

/-- `Elem_ok` -/
def elemSegment (C : Context) (e : Elem) : V Unit := do
  let rt ← reftype C e.reftype
  e.exprs.forM (constantExpr C · rt.toValType)
  match e.elemmode with
  | .PASSIVE | .DECLARE => pure ()
  | .ACTIVE x o => do
    let tt ← look "table" C.tables x
    if ¬matchesRef rt tt.reftype then throw (.mismatch "element segment of another type than its table")
    constantExpr C o tt.addrtype.toValType

/-- `Start_ok` -/
def startFunction (C : Context) (s : Start) : V Unit := do
  let (_, ts, us) ← look "function" C.funcs s.funcidx
  if ts.isEmpty ∧ us.isEmpty then pure () else throw .start

/-- `Externidx_ok`; `tags` has the types of the tags. -/
def exportType (C : Context) (tags : Array DefType) : ExternIdx → V ExternType
  | .TAG x => do pure (.TAG (← look "tag" tags x).toTypeUse)
  | .GLOBAL x => do pure (.GLOBAL (← look "global" C.globals x))
  | .MEM x => do pure (.MEM (← look "memory" C.mems x))
  | .TABLE x => do pure (.TABLE (← look "table" C.tables x))
  | .FUNC x => do pure (.FUNC (← look "function" C.funcs x).1.toTypeUse)

/-- The name that is there twice. -/
def repeated : (seen : Std.HashSet String) → List Export → Option Name
  | _, [] => none
  | seen, e :: es => let name := String.ofList e.name; if seen.contains name then some e.name else repeated (seen.insert name) es

/-- The types, group by group. -/
def addAllTypes (C : Context) (types : List TypeDef) : V Context := types.foldlM (fun C t => addTypes C t.rectype) C

/-- The imports, and their external types behind `xts`. -/
def addImports (C : Context) (xts : Array ExternType) (is : List Import) : V (Context × Array ExternType) :=
  is.foldlM (init := (C, xts)) fun (C, xts) i => do let (C, xt) ← addExtern C i.externtype; pure (C, xts.push xt)

/-- The types of the functions that a module defines, with what they take and give. -/
def funcTypes (C : Context) (fs : List Func) : V (List (DefType × List ValType × List ValType)) :=
  fs.mapM fun f => do let (ts, us) ← functype C f.typeidx; pure (← look "type" C.types f.typeidx, ts, us)

/-- The functions that a module names outside of its functions: `ref.func` can name them. -/
def refsOf (m : Module) : List FuncIdx := (Spec.funcidx_nonfuncs (.mk m.globals m.mems m.tables m.elems m.exports)).getD []

/-- The context with what a module defines, `C` of `Module_ok`, from that of its constant expressions, `C'`, and that of its imports. Beside it are the types of its own tags. -/
def define (C' imported : Context) (m : Module) : V (Context × List DefType) := do
  let tags ← m.tags.mapM fun t => tagtype C' t.tagtype
  let all ← m.globals.foldlM addGlobal C'
  let mems ← m.mems.mapM fun mem => memtype mem.memtype
  let tables ← m.tables.mapM (table C')
  let elems ← m.elems.mapM fun e => reftype C' e.reftype
  pure ({ all with
    tags := imported.tags ++ (tags.map (·.2)).toArray, mems := imported.mems ++ mems.toArray, tables := imported.tables ++ tables.toArray, datas := m.datas.length, elems := elems.toArray }, tags.map (·.1))

/-- What can name everything: functions, segments and the start function. -/
def bodies (C : Context) (m : Module) : V Unit := do
  m.funcs.forM (function C)
  m.datas.forM (dataSegment C)
  m.elems.forM (elemSegment C)
  match m.start? with
  | some s => startFunction C s
  | none => pure ()

/-- The defined type of a tag. -/
def tagOf : ExternType → Option DefType
  | .TAG tu => Spec.as_deftype tu
  | _ => none

/-- The defined types of the tags that are imported. -/
def importedTags (xts : Array ExternType) : Array DefType := xts.filterMap tagOf

/-- The context that functions, segments and exports stand in, with the external types of the imports and the types of all tags. Nothing of it asks for the code of a function. -/
def surroundings (m : Module) : V (Context × Array ExternType × Array DefType) := do
  let types ← addAllTypes {} m.types
  let (imported, imports) ← addImports types #[] m.imports
  let funcs ← funcTypes types m.funcs
  -- Constant expressions see the types, the imported globals and every function.
  let C' := { types with globals := imported.globals, funcs := imported.funcs ++ funcs.toArray, refs := Std.HashSet.ofList ((refsOf m).map (·.toNat)) }
  let (C, tags) ← define C' imported m
  pure (C, imports, importedTags imports ++ tags.toArray)

/-- The type of a module, or the condition that it does not meet (spec 016 FR12, FR16). -/
def validate (m : Module) : V ModuleType := do
  let (C, imports, tags) ← surroundings m
  bodies C m
  let exports ← m.exports.mapM fun e => exportType C tags e.externidx
  match repeated {} m.exports with
  | some name => throw (.exported name)
  | none => pure (.mk imports.toList exports)


end Wasm.Validation

namespace Wasm

/-- Whether a module is valid: its type, or the condition that failed. With a proposal off, a module that has something of it is not (spec 016 FR4); and one with legacy instructions for
exceptions has nothing that came after release 3.0, nor what release 3.0 has in their place. -/
def validate (m : Module) (f : Features := {}) : Except Validation.Invalid ModuleType := do
  match f.missing m with
  | some p => throw (.needs p)
  | none => match m.legacyBeside with
    | some what => throw (.legacyBeside what)
    | none => Validation.validate m

end Wasm
