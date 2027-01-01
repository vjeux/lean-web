import Wasm.Machine.Show
import Wasm.Machine.Step

/-!
# Instances of modules, and runs

`instantiate` does what the source's `$instantiate` says: the values of globals, tables and segments are found first, then everything is allocated, and what is left is a configuration that runs the active segments and
the start function. What that wrote stays, also where it ends in a trap (spec 016 FR11).
-/

namespace Wasm.Machine

/-- Why a module has no instance. -/
inductive LinkError where
  /-- There are not as many external values as imports. -/
  | missing
  | incompatible (place : Nat)
  /-- A memory or a table of the module has more pages or entries than there is room for (`Profile.pages`, `Profile.entries`). -/
  | noRoom (what : String)
  /-- A constant expression has no value, which cannot happen to a valid module. -/
  | stuck (what : String)
deriving Repr, DecidableEq

def LinkError.text : LinkError → String
  | .missing => "there is not a value for every import"
  | .incompatible k => s!"import {k} does not match the type of what is given for it"
  | .noRoom what => s!"there is no room for {what}"
  | .stuck what => s!"the machine has no rule for {what}"

instance : ToString LinkError := ⟨LinkError.text⟩

/-- The type of what is at an external address. -/
def typeOfExtern (s : Store) : ExternAddr → Option ExternType
  | .TAG a => s.tags[a]?.map fun dt => .TAG dt.toTypeUse
  | .GLOBAL a => s.globals[a]?.map fun g => .GLOBAL g.TYPE
  | .MEM a => s.mems[a]?.map fun m => .MEM m.type
  | .TABLE a => s.tables[a]?.map fun t => .TABLE t.type
  | .FUNC a => s.funcs[a]?.map fun f => .FUNC f.type.toTypeUse

/-- The value of a constant expression: as many steps as it has instructions, and one for its end. -/
def constant (P : Profile) (s : Store) (home : Instance) (e : Expr) : Except LinkError (Store × Val) :=
  go (e.length + 2) { store := s, frame := { arity := 1, home := home, code := e } }
where
  go : Nat → Config → Except LinkError (Store × Val)
    | 0, _ => .error (.stuck "a constant expression that goes on")
    | n + 1, c => match next P c with
      | .step c => go n c
      | .done s (.values [v]) => .ok (s, v)
      | .stuck what => .error (.stuck what)
      | _ => .error (.stuck "a constant expression without a value")

/-- The closed types of a module, and what each stands for. -/
def typesOf (m : Module) : Option (Array DefType × Array CompType) := do
  let ts ← m.types.foldlM (init := #[]) fun ts t => Types.addType ts t.rectype
  some (ts, ← ts.mapM Types.expand)

/-- With the external addresses of its imports. -/
def importing (home : Instance) : List ExternAddr → Instance
  | [] => home
  | x :: xs => importing (match x with
    | .TAG a => { home with tags := home.tags.push a }
    | .GLOBAL a => { home with globals := home.globals.push a }
    | .MEM a => { home with mems := home.mems.push a }
    | .TABLE a => { home with tables := home.tables.push a }
    | .FUNC a => { home with funcs := home.funcs.push a }) xs

/-- Whether each external address has the type of its import. -/
def linked (s : Store) (ts : Array DefType) (m : Module) (imports : List ExternAddr) : Except LinkError Unit := do
  if imports.length ≠ m.imports.length then throw .missing
  ((m.imports.zip imports).zipIdx).forM fun ((i, x), k) =>
    match typeOfExtern s x, Types.closeExtern ts i.externtype with
    | some a, some b => if Types.matchesExtern a b then pure () else throw (.incompatible k)
    | _, _ => throw (.incompatible k)

def given {α : Type} (what : String) : Option α → Except LinkError α
  | some a => .ok a
  | none => .error (.stuck what)

/-- Whether there is room for the memories and tables that a module defines. "Restrictions on the following dimensions may be imposed during execution of a WebAssembly program: … the size of a table instance, the size of
a memory instance" (`appendix/implementation.rst`, Execution). -/
def roomFor (P : Profile) (m : Module) : Except LinkError Unit := do
  if m.mems.any fun mem => exceeds mem.memtype.limits.u64.toNat P.pages then throw (.noRoom "a memory")
  if m.tables.any fun t => exceeds t.tabletype.limits.u64.toNat P.entries then throw (.noRoom "a table")

/-- An address of the new instance under a name. -/
def exportOf (home : Instance) (e : Export) : Option ExportInst := (match e.externidx with
  | .TAG x => home.tags[x.toNat]?.map ExternAddr.TAG
  | .GLOBAL x => home.globals[x.toNat]?.map ExternAddr.GLOBAL
  | .MEM x => home.mems[x.toNat]?.map ExternAddr.MEM
  | .TABLE x => home.tables[x.toNat]?.map ExternAddr.TABLE
  | .FUNC x => home.funcs[x.toNat]?.map ExternAddr.FUNC).map fun a => ⟨e.name, a⟩

/-- `$instantiate`: the place of the instance, and the configuration that goes on with its segments and its start function. -/
def instantiate (P : Profile) (s : Store) (m : Module) (imports : List ExternAddr) : Except LinkError (Nat × Config) := do
  let (types, shapes) : Array DefType × Array CompType ← given "types" (typesOf m)
  linked s types m imports
  roomFor P m
  let self := s.instances.size
  let home := importing { types := types, shapes := shapes } imports
  -- Functions, whose addresses constant expressions can name.
  let firstFunc := s.funcs.size
  let funcs ← m.funcs.mapM fun f => do
    let dt ← given "a function's type" types[f.typeidx.toNat]?
    match shapes[f.typeidx.toNat]? with
    | some (CompType.FUNC t_1s t_2s) => pure (⟨dt, t_1s.length, t_2s.length, self, f.toFuncCode⟩ : Function)
    | _ => throw (.stuck "a function's type")
  let s := { s with funcs := s.funcs ++ funcs.toArray, instances := s.instances.push {} }
  let home := { home with funcs := home.funcs ++ (List.range funcs.length).toArray.map (firstFunc + ·) }
  -- Each global can use those before it.
  let (s, early, globals) ← m.globals.foldlM (init := (s, home, (#[] : Array GlobalInst))) fun (s, home, gs) g => do
    let gt ← given "a global's type" (Types.closeGlobal types g.globaltype)
    let (s, v) ← constant P s home g.expr
    let a := s.globals.size
    pure ({ s with globals := s.globals.push ⟨gt, v⟩ }, { home with globals := home.globals.push a }, gs.push ⟨gt, v⟩)
  let value (s : Store) (e : Expr) : Except LinkError (Store × Ref) := do
    let (s, v) ← constant P s early e
    pure (s, ← given "a reference" (ref? v))
  let (s, tables) ← m.tables.foldlM (init := (s, (#[] : Array Table))) fun (s, ts) t => do
    let tt ← given "a table's type" (Types.closeTable types t.tabletype)
    let (s, r) ← value s t.expr
    pure (s, ts.push ⟨tt, Array.replicate tt.limits.u64.toNat r⟩)
  let (s, elems) ← m.elems.foldlM (init := (s, (#[] : Array Elem))) fun (s, es) e => do
    let (s, rs) ← e.exprs.foldlM (init := (s, Array.emptyWithCapacity e.exprs.length)) fun (s, rs) e => do let (s, r) ← value s e; pure (s, rs.push r)
    let et ← given "a segment's type" (Types.closeRef types e.reftype)
    pure (s, es.push ⟨et, rs⟩)
  let tags ← m.tags.mapM fun t => given "a tag's type" (Types.closeUse types t.tagtype)
  let from_ (first count : Nat) : Array Nat := (List.range count).toArray.map (first + ·)
  let home := { home with
    tags := home.tags ++ from_ s.tags.size tags.length
    globals := home.globals ++ from_ s.globals.size globals.size
    mems := home.mems ++ from_ s.mems.size m.mems.length
    tables := home.tables ++ from_ s.tables.size tables.size
    datas := from_ s.datas.size m.datas.length
    elems := from_ s.elems.size elems.size }
  let exports ← given "an export" (m.exports.mapM (exportOf home))
  let home := { home with exports := exports }
  let s := { s with
    tags := s.tags ++ tags.toArray
    globals := s.globals ++ globals
    mems := s.mems ++ m.mems.toArray.map fun mem => ⟨mem.memtype, zeros (mem.memtype.limits.u64.toNat * 65536)⟩
    tables := s.tables ++ tables
    datas := s.datas ++ m.datas.toArray.map fun d => ⟨d.bytes.toArray⟩
    elems := s.elems ++ elems
    instances := s.instances.set! self home }
  let elemCode ← given "a segment" ((m.elems.zipIdx).mapM fun (e, i) => Spec.runelem_ (BitVec.ofNat 32 i) e)
  let dataCode ← given "a segment" ((m.datas.zipIdx).mapM fun (d, i) => Spec.rundata_ (BitVec.ofNat 32 i) d)
  let start : List Instr := match m.start? with
    | some st => [.CALL st.funcidx]
    | none => []
  pure (self, { store := s, frame := { arity := 0, home := home, code := elemCode.flatten ++ dataCode.flatten ++ start } })

/-- `$invoke`: a call of a function with arguments of its types. -/
def invoke (s : Store) (a : FuncAddr) (arguments : List Val) : Option Config := do
  let f ← s.funcs[a]?
  let CompType.FUNC t_1s t_2s ← Types.expand f.type | none
  if arguments.length = t_1s.length ∧ (arguments.zip t_1s).all (fun (v, t) => hasType s v t) then
    some { store := s, frame := { arity := t_2s.length, vals := arguments.reverse, code := [.REF_FUNC_ADDR a, .CALL_REF f.type.toTypeUse] } }
  else none

/-- The call of a function that an instance exports under a name. -/
def callExport (s : Store) (i : Nat) (name : String) (arguments : List Val) : Option Config := do
  let .FUNC a := (← (← s.instances[i]?).exports.find? (·.NAME = name.toList)).ADDR | none
  invoke s a arguments

/-- The first one, of however many results. -/
def first : (count : Nat) → Nat := fun _ => 0

/-- A run up to a call of the host, its end, or so many steps. Where the specification leaves something open, `pick` says which result is taken, by its number, of so many. -/
def run (P : Profile) (pick : (count : Nat) → Nat) : (steps : Nat) → Config → Next
  | 0, c => .step c
  | n + 1, c => match next P c with
    | .step c => run P pick n c
    | .ask cs => if pick cs.count < cs.count then match cs.get (pick cs.count) with
        | some c => run P pick n c
        | none => .stuck "a choice"
      else .stuck "a choice"
    | other => other

/-- The configuration that goes on with the results of the host. -/
def answered (c : Config) (results : List Val) : Config := c.put (results.reverse ++ c.frame.vals)

end Wasm.Machine
