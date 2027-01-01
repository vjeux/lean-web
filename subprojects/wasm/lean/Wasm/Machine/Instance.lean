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
  /-- There is more of a dimension than the profile allows, which is `most`. -/
  | over (d : Limit.Execution) (most : Nat)
  /-- A constant expression has no value, which cannot happen to a valid module. -/
  | stuck (what : String)
deriving Repr, DecidableEq

def LinkError.text : LinkError → String
  | .missing => "there is not a value for every import"
  | .incompatible k => s!"import {k} does not match the type of what is given for it"
  | .noRoom what => s!"there is no room for {what}"
  | .over d most => Limit.above d.text most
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
      | .done _ (.exhausted d most) => .error (.over d most)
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

/-- So many addresses, from this one on. -/
def from_ (first count : Nat) : Array Nat := (List.range' first count).toArray

/-- What constant expressions see of an instance that isn't there yet: its types, the globals that it imports, and its functions, whose addresses are known before any of them is there. -/
def early (s : Store) (m : Module) (types : Array DefType) (shapes : Array CompType) (imports : List ExternAddr) : Instance :=
  let given := importing {} imports
  { types := types, shapes := shapes, globals := given.globals, funcs := given.funcs ++ from_ s.funcs.size m.funcs.length }

/-- The value of one global. The global is in the store then, with its type as it is written, until the instance gets its own. -/
def globalValue (P : Profile) : Store × Instance × Array Val → Global → Except LinkError (Store × Instance × Array Val)
  | (s, home, vs), g => do
    let (s, v) ← constant P s home g.expr
    pure ({ s with globals := s.globals.push ⟨g.globaltype, v⟩ }, { home with globals := home.globals.push s.globals.size }, vs.push v)

/-- `$evalglobals`: the values of a module's globals. Each can use those before it. -/
def globalValues (P : Profile) (s : Store) (home : Instance) (gs : List Global) : Except LinkError (Store × Instance × Array Val) := gs.foldlM (globalValue P) (s, home, #[])

/-- The reference that a constant expression gives. -/
def refValue (P : Profile) (home : Instance) : Store × Array Ref → Expr → Except LinkError (Store × Array Ref)
  | (s, rs), e => do
    let (s, v) ← constant P s home e
    pure (s, rs.push (← given "a constant expression that is no reference" (ref? v)))

/-- `$evalexprs`: those of a list of them. -/
def refValues (P : Profile) (s : Store) (home : Instance) (es : List Expr) : Except LinkError (Store × Array Ref) := es.foldlM (refValue P home) (s, Array.emptyWithCapacity es.length)

def segmentValue (P : Profile) (home : Instance) : Store × Array (Array Ref) → List Expr → Except LinkError (Store × Array (Array Ref))
  | (s, rss), es => do
    let (s, rs) ← refValues P s home es
    pure (s, rss.push rs)

/-- `$evalexprss`: those of element segments. -/
def segmentValues (P : Profile) (s : Store) (home : Instance) (ess : List (List Expr)) : Except LinkError (Store × Array (Array Ref)) := ess.foldlM (segmentValue P home) (s, Array.emptyWithCapacity ess.length)

/-- A function of the module whose instance is at `self`. -/
def functionOf (types : Array DefType) (shapes : Array CompType) (self : Nat) (f : Func) : Option Function := do
  let dt ← types[f.typeidx.toNat]?
  let .FUNC t_1s t_2s ← shapes[f.typeidx.toNat]? | none
  some ⟨dt, t_1s.length, t_2s.length, self, f.toFuncCode⟩

/-- `$allocmodule`: everything that a module defines, with the values that were found for it, and its instance. -/
def allocate (s : Store) (m : Module) (types : Array DefType) (shapes : Array CompType) (imports : List ExternAddr) (vals : Array Val) (refs : Array Ref) (segments : Array (Array Ref)) : Option (Store × Instance) := do
  let tags ← m.tags.mapM fun t => Types.closeUse types t.tagtype
  let globals ← (m.globals.zip vals.toList).mapM fun (g, v) => (Types.closeGlobal types g.globaltype).map fun gt => (⟨gt, v⟩ : GlobalInst)
  let tables ← (m.tables.zip refs.toList).mapM fun (t, r) => (Types.closeTable types t.tabletype).map fun tt => (⟨tt, Array.replicate tt.limits.u64.toNat r⟩ : Table)
  let elems ← (m.elems.zip segments.toList).mapM fun (e, rs) => (Types.closeRef types e.reftype).map fun rt => (⟨rt, rs⟩ : Elem)
  let self := s.instances.size
  let funcs ← m.funcs.mapM (functionOf types shapes self)
  let given := importing {} imports
  let home : Instance := {
    types := types
    shapes := shapes
    tags := given.tags ++ from_ s.tags.size tags.length
    globals := given.globals ++ from_ s.globals.size globals.length
    mems := given.mems ++ from_ s.mems.size m.mems.length
    tables := given.tables ++ from_ s.tables.size tables.length
    funcs := given.funcs ++ from_ s.funcs.size funcs.length
    datas := from_ s.datas.size m.datas.length
    elems := from_ s.elems.size elems.length }
  let home := { home with exports := ← m.exports.mapM (exportOf home) }
  some ({ s with
    tags := s.tags ++ tags.toArray
    globals := s.globals ++ globals.toArray
    mems := s.mems ++ (m.mems.map fun mem => (⟨mem.memtype, zeros (mem.memtype.limits.u64.toNat * 65536)⟩ : Memory)).toArray
    tables := s.tables ++ tables.toArray
    funcs := s.funcs ++ funcs.toArray
    datas := s.datas ++ (m.datas.map fun d => (⟨d.bytes.toArray⟩ : ByteArray)).toArray
    elems := s.elems ++ elems.toArray
    instances := s.instances.push home }, home)

/-- The instructions of active segments, and the call of the start function. -/
def startCode (m : Module) : Option (List Instr) := do
  let elems ← m.elems.zipIdx.mapM fun (e, i) => do Spec.runelem_ (← uN.mk? 32 i) e
  let datas ← m.datas.zipIdx.mapM fun (d, i) => do Spec.rundata_ (← uN.mk? 32 i) d
  some (elems.flatten ++ datas.flatten ++ match m.start? with
    | some st => [.CALL st.funcidx]
    | none => [])

/-- `$instantiate`: the place of the instance, and the configuration that goes on with its segments and its start function. -/
def instantiate (P : Profile) (s : Store) (m : Module) (imports : List ExternAddr) : Except LinkError (Nat × Config) := do
  let (types, shapes) ← given "types" (typesOf m)
  linked s types m imports
  roomFor P m
  let (s, home, vals) ← globalValues P s (early s m types shapes imports) m.globals
  let (s, refs) ← refValues P s home (m.tables.map (·.expr))
  let (s, segments) ← segmentValues P s home (m.elems.map (·.exprs))
  let (s', home) ← given "a part of the module" (allocate s m types shapes imports vals refs segments)
  pure (s.instances.size, { store := s', frame := { arity := 0, home := home, code := ← given "a segment" (startCode m) } })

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
