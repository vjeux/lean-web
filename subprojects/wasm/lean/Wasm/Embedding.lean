import Wasm.Binary.Modules
import Wasm.Limits.Modules
import Wasm.Machine.Instance
import Wasm.Text.Parser
import Wasm.Validation.Modules

/-!
# The embedding interface as functions

What `Wasm.Embed` says of each operation of the document's appendix (`appendix/embedding.rst`), as a function on the machine's store, for the embeddings that run programs (spec 016 FR15). An operation has the
document's name, and `none` is its `error`.

A call goes on until the host has to do something: `Paused` says what. An embedding answers with `answered`, `thrown` or `resumed`, and the run goes on. So the functions of the host are whatever an embedding has
for them, and may call WebAssembly again.
-/

namespace Wasm.Embedding

open Machine (Profile Outcome)

/-- The machine's store and configuration, and not the source's. -/
abbrev Store := Machine.Store
abbrev Config := Machine.Config

def store_init : Store := {}

/-! ## Modules -/

def module_decode (bytes : ByteArray) (f : Features := {}) : Option Module := (Binary.decode bytes {} f).toOption

/-- The module that a text is, if it is one. -/
def module_parse (source : String) (f : Features := {}) : Option Module := (Text.parse source f).toOption

/-- The type of a valid module. -/
def module_validate (m : Module) (f : Features := {}) : Option ModuleType := (validate m f).toOption

/-- The imports of a module that has this type. -/
def module_imports (m : Module) (mt : ModuleType) : List (Name × Name × ExternType) := (m.imports.zip mt.externtypes).map fun (i, xt) => (i.name, i.name_2, xt)

/-- The exports of a module that has this type. -/
def module_exports (m : Module) (mt : ModuleType) : List (Name × ExternType) := (m.exports.zip mt.externtypes_2).map fun (e, xt) => (e.name, xt)

/-- A custom section: all of its bytes from its id on, and in these the bytes of its name and what stands behind the name. -/
structure CustomBytes where
  section_ : ByteArray
  name : ByteArray
  contents : ByteArray

/-- The custom sections of a module that was decoded from these bytes, in their order. -/
def custom_sections (bytes : ByteArray) : List CustomBytes :=
  let sections := Limit.sectionsOf bytes bytes.size 8
  -- A section begins where the one before it ends, and the first one behind the eight bytes of the preamble.
  (sections.zip (8 :: sections.map fun (_, _, j) => j)).filterMap fun ((id, i, j), start) =>
    if id = 0 then match Binary.u32 bytes i with
      | .ok n k => some ⟨bytes.extract start j, bytes.extract k (k + n.toNat), bytes.extract (k + n.toNat) j⟩
      | .fail _ _ => none
    else none

/-! ## Runs -/

/-- Why there is an error. The document has one word for all of these, and an embedding can tell them apart. -/
inductive Reason where
  | link (why : Machine.LinkError)
  | trap (why : Machine.Trap)
  | exhausted
deriving Repr, DecidableEq

/-- Where a run stands still. -/
inductive Paused where
  | ends (s : Store) (o : Outcome)
  /-- The instruction `memory.grow x` was executed, and its result is on the stack. -/
  | grown (x : MemIdx) (c : Config)
  /-- A function of the host is called. -/
  | calls (name : String) (arguments : List Val) (c : Config)
  /-- The thread waits at a byte of a shared memory, if so many bits there are this number, for so many nanoseconds or without an end. -/
  | waits (a : MemAddr) (place width expected : Nat) (time : Option Nat) (c : Config)
  /-- At most so many threads that wait at a byte of a shared memory are to be woken. -/
  | notifies (a : MemAddr) (place most : Nat) (c : Config)
  /-- No rule applies, which cannot happen to a valid module. -/
  | stuck (what : String)
  | tooLong

/-- The memory that grows by the next instruction, if it is one for that. -/
def growing (c : Config) : Option MemIdx := match c.frame.code with
  | .MEMORY_GROW x :: _ => some x
  | _ => none

/-- On to the next place where a run stands still, in so many steps at most. Of several results that the document allows it is the first one. -/
def run (P : Profile) : (steps : Nat) → Config → Paused
  | 0, _ => .tooLong
  | n + 1, c =>
    let on (d : Config) : Paused := match growing c with
      | some x => .grown x d
      | none => run P n d
    match Machine.next P c with
    | .step d => on d
    | .ask cs => match if 0 < cs.count then cs.get 0 else none with
      | some d => on d
      | none => .stuck "a choice"
    | .host name arguments d => .calls name arguments d
    | .wait a place width expected time d => .waits a place width expected time d
    | .notify a place most d => .notifies a place most d
    | .done s o => .ends s o
    | .stuck what => .stuck what

/-- The instance that a module gets, and the configuration that runs its segments and its start function. -/
def module_instantiate (P : Profile) (s : Store) (m : Module) (imports : List ExternAddr) : Except Reason (Nat × Config) := (Machine.instantiate P s m imports).mapError .link

def func_invoke (s : Store) (a : FuncAddr) (arguments : List Val) : Option Config := Machine.invoke s a arguments

/-- The function of the host returned these values. -/
def answered (c : Config) (results : List Val) : Config := Machine.answered c results

/-- The function of the host threw an exception. -/
def thrown (c : Config) (a : ExnAddr) : Config := { c with frame := { c.frame with code := .REF_EXN_ADDR a :: .THROW_REF :: c.frame.code } }

/-- The value on the top of the stack. -/
def top (c : Config) : Option Val := c.frame.vals.head?

/-! ## Instances and functions -/

def instance_export (s : Store) (i : Nat) (name : Name) : Option ExternAddr := do ((← s.instances[i]?).exports.find? (·.NAME = name)).map (·.ADDR)

/-- The defined type of a function type that stands alone: `(rec (type ct)).0`. -/
def defined (ct : CompType) : DefType := .DEF (.REC [.SUB (some .FINAL) [] ct]) 0

def func_alloc (s : Store) (dt : DefType) (host : String) : Option (Store × FuncAddr) := match Types.expand dt with
  | some (.FUNC ts us) => some ({ s with funcs := s.funcs.push ⟨dt, ts.length, us.length, 0, .HOSTFUNC host⟩ }, s.funcs.size)
  | _ => none

def func_type (s : Store) (a : FuncAddr) : Option DefType := s.funcs[a]?.map (·.type)

/-- The functions of the instance that a function belongs to; `some none` for one of the host. -/
def func_module (s : Store) (a : FuncAddr) : Option (Option (Array FuncAddr)) := do
  let f ← s.funcs[a]?
  match f.code with
  | .HOSTFUNC _ => some none
  | _ => some (some (← s.instances[f.home]?).funcs)

/-! ## Tables -/

/-- An entry for each place of a new table, if there is room for as many. -/
def table_alloc (P : Profile) (s : Store) (tt : TableType) (r : Ref) : Option (Store × TableAddr) :=
  let n := tt.limits.u64.toNat
  if Machine.exceeds n P.entries then none else some ({ s with tables := s.tables.push ⟨tt, Array.replicate n r⟩ }, s.tables.size)

def table_type (s : Store) (a : TableAddr) : Option TableType := s.tables[a]?.map (·.type)
def table_read (s : Store) (a : TableAddr) (i : Nat) : Option Ref := do (← s.tables[a]?).refs[i]?
def table_size (s : Store) (a : TableAddr) : Option Nat := s.tables[a]?.map (·.refs.size)

def table_write (s : Store) (a : TableAddr) (i : Nat) (r : Ref) : Option Store := do
  if i < (← s.tables[a]?).refs.size then some { s with tables := s.tables.modify a fun t => { t with refs := t.refs.set! i r } } else none

def table_grow (P : Profile) (s : Store) (a : TableAddr) (n : Nat) (r : Ref) : Option Store := do
  let ⟨⟨at_, lim, rt⟩, refs⟩ ← s.tables[a]?
  let new := refs.size + n
  if new < 2 ^ Spec.size at_.toNumType ∧ ¬Machine.exceeds new (lim.u64?.map (·.toNat)) ∧ ¬Machine.exceeds new P.entries then
    some { s with tables := s.tables.modify a fun t => ⟨.mk at_ ⟨BitVec.ofNat 64 new, lim.u64?⟩ rt, t.refs ++ Array.replicate n r⟩ }
  else none

/-! ## Memories -/

def pageSize : Nat := 65536

def mem_alloc (P : Profile) (s : Store) (mt : MemType) : Option (Store × MemAddr) :=
  let n := mt.limits.u64.toNat
  if Machine.exceeds n P.pages then none else some ({ s with mems := s.mems.push ⟨mt, Machine.zeros (n * pageSize)⟩ }, s.mems.size)

def mem_type (s : Store) (a : MemAddr) : Option MemType := s.mems[a]?.map (·.type)
def mem_size (s : Store) (a : MemAddr) : Option Nat := s.mems[a]?.map (·.bytes.size / pageSize)

/-- Every memory has whole pages. One without is not in the store of a program, and the document's operation has no answer for it. -/
def mem_grow (P : Profile) (s : Store) (a : MemAddr) (n : Nat) : Option Store := do
  let ⟨⟨at_, lim, share?⟩, bytes⟩ ← s.mems[a]?
  let new := bytes.size / pageSize + n
  if bytes.size % pageSize = 0 ∧ new ≤ 2 ^ (Spec.size at_.toNumType - 16) ∧ ¬Machine.exceeds new (lim.u64?.map (·.toNat)) ∧ ¬Machine.exceeds new P.pages then
    some { s with mems := s.mems.modify a fun m => ⟨.PAGE at_ ⟨BitVec.ofNat 64 new, lim.u64?⟩ share?, m.bytes ++ Machine.zeros (n * pageSize)⟩ }
  else none

def mem_read (s : Store) (a : MemAddr) (i : Nat) : Option UInt8 := do (← s.mems[a]?).bytes.data[i]?

def mem_write (s : Store) (a : MemAddr) (i : Nat) (b : UInt8) : Option Store := do
  if i < (← s.mems[a]?).bytes.size then some { s with mems := s.mems.modify a fun m => { m with bytes := ⟨m.bytes.data.setIfInBounds i b⟩ } } else none

/-- All bytes of a memory at once: a buffer of JavaScript is the memory itself. -/
def mem_bytes (s : Store) (a : MemAddr) : Option ByteArray := s.mems[a]?.map (·.bytes)

/-- As many bytes in the place of those of a memory. -/
def mem_replace (s : Store) (a : MemAddr) (bytes : ByteArray) : Option Store := do
  if (← s.mems[a]?).bytes.size = bytes.size then some { s with mems := s.mems.modify a fun m => { m with bytes } } else none

/-! ## Tags, exceptions and globals -/

def tag_alloc (s : Store) (dt : DefType) : Store × TagAddr := ({ s with tags := s.tags.push dt }, s.tags.size)
def tag_type (s : Store) (a : TagAddr) : Option DefType := s.tags[a]?
def exn_alloc (s : Store) (a : TagAddr) (vals : List Val) : Store × ExnAddr := ({ s with exns := s.exns.push ⟨a, vals⟩ }, s.exns.size)
def exn_tag (s : Store) (a : ExnAddr) : Option TagAddr := s.exns[a]?.map (·.tag)
def exn_read (s : Store) (a : ExnAddr) : Option (List Val) := s.exns[a]?.map (·.fields)
def global_alloc (s : Store) (gt : GlobalType) (v : Val) : Store × GlobalAddr := ({ s with globals := s.globals.push ⟨gt, v⟩ }, s.globals.size)
def global_type (s : Store) (a : GlobalAddr) : Option GlobalType := s.globals[a]?.map (·.TYPE)
def global_read (s : Store) (a : GlobalAddr) : Option Val := s.globals[a]?.map (·.VALUE)

def global_write (s : Store) (a : GlobalAddr) (v : Val) : Option Store := do
  if (← s.globals[a]?).TYPE.mut?.isSome then some { s with globals := s.globals.modify a fun ⟨type, _⟩ => ⟨type, v⟩ } else none

/-! ## Arrays, which an embedding with builtins reads and writes -/

def array_read (s : Store) (a : ArrayAddr) : Option (Array FieldVal) := s.arrays[a]?.map (·.fields)

def array_write (s : Store) (a : ArrayAddr) (i : Nat) (f : FieldVal) : Option Store := do
  if i < (← s.arrays[a]?).fields.size then some { s with arrays := s.arrays.modify a fun ⟨type, fields⟩ => ⟨type, fields.set! i f⟩ } else none

/-! ## Values and matching -/

def ref_type (s : Store) (r : Ref) : Option RefType := Machine.typeOfRef s r
def val_default (t : ValType) : Option Val := (Spec.default_ t).join
def match_valtype (a b : ValType) : Bool := Types.matchesVal a b
def match_externtype (a b : ExternType) : Bool := Types.matchesExtern a b

/-- Whether a memory type and a table type of closed types are valid. -/
def memtype_ok (mt : MemType) : Bool := (Validation.memtype mt).toOption.isSome
def tabletype_ok (tt : TableType) : Bool := (Validation.tabletype {} tt).toOption.isSome

end Wasm.Embedding
