import Wasm.Limits.Modules
import Wasm.Names.Binary
import Wasm.Validation.Instructions

/-!
# What the indices of a name section stand for

A name section names things by their indices, so it fits a module only where the module has them. The proposal adds an index space for this: all labels of a function, in the order in which they are written.
`check` says what is the first that does not fit, and accepts exactly the sections that do (spec 016 FR17). The module is what it is, whatever its names are.
-/

namespace Wasm.Extended

open Limit (instrsOfEach blockType?)

/-! ## The index spaces of a module -/

/-- "The index spaces for tags, globals, memories, tables, and functions include respective imports declared in the same module. The indices of these imports precede the indices of other definitions in the same
index space." -/
def space {α : Type} (m : Module) (imported : ExternType → Option α) (defined : List α) : List α := m.imports.filterMap (fun i => imported i.externtype) ++ defined

/-- The functions of a module by their type, with their code where the module defines them. -/
def functions (m : Module) : List (TypeUse × Option Func) := space m (fun | .FUNC tu => some (tu, none) | _ => none) (m.funcs.map fun f => (.IDX f.typeidx, some f))

def tables (m : Module) : List TableType := space m (fun | .TABLE tt => some tt | _ => none) (m.tables.map (·.tabletype))

def memories (m : Module) : List MemType := space m (fun | .MEM mt => some mt | _ => none) (m.mems.map (·.memtype))

def globals (m : Module) : List GlobalType := space m (fun | .GLOBAL gt => some gt | _ => none) (m.globals.map (·.globaltype))

def tags (m : Module) : List TagType := space m (fun | .TAG tt => some tt | _ => none) (m.tags.map (·.tagtype))

/-- The definitions of a module's types, closed. A module that is not valid can have none. -/
def closedTypes (m : Module) : Array DefType := (m.types.foldlM (fun ts t => Types.addType ts t.rectype) #[]).getD #[]

/-- What the context has of a module, before one of its functions is looked at: a list for each index space, "describing each defined entry in that space". Its types are closed. The text has a context only for a module that is
valid; in one that is not, a type that cannot be closed stays as it is, so that each list is as long as its index space. -/
def moduleContext (m : Module) : Wasm.Context :=
  let ts := closedTypes m
  { TYPES := ts.toList, TAGS := (tags m).map fun tu => ((Types.closeUse ts tu).map DefType.toTypeUse).getD tu, GLOBALS := (globals m).map fun gt => (Types.closeGlobal ts gt).getD gt, MEMS := memories m,
    TABLES := (tables m).map fun tt => (Types.closeTable ts tt).getD tt, FUNCS := (functions m).map fun (tu, _) => (Types.closeUse ts tu).getD ⟨.REC [], 0⟩, DATAS := m.datas.map fun _ => .OK,
    ELEMS := m.elems.map fun e => (Types.closeRef ts e.reftype).getD e.reftype, LOCALS := [], LABELS := [], RETURN := none,
    REFS := (Spec.funcidx_nonfuncs (.mk m.globals m.mems m.tables m.elems m.exports)).getD [], CATCHES := [], RECS := [] }

/-- The parameters and results of a type that a module uses, if it is one of functions. -/
def signature (C : Wasm.Context) : TypeUse → List ValType × List ValType
  | .IDX x => match C.TYPES[x.toNat]?.bind Types.expand with
    | some (.FUNC ts us) => (ts, us)
    | _ => ([], [])
  | _ => ([], [])

/-! ## The labels of a function -/

/-- The context of the proposal has one field more: "Function-Wide Labels: the list of labels declared in the current function, represented by their result type." No rule of validation asks for it. -/
structure Context extends Wasm.Context where
  FUNCLABELS : List ResultType

/-- The result type of the label of a structured control instruction, which is what a branch to it takes along: to the beginning of a loop its parameters, and else the results. -/
def labelType (C : Wasm.Context) (i : Instr) : Option ResultType :=
  let of : BlockType → List ValType × List ValType
    | .RESULT t? => ([], t?.toList)
    | .IDX x => signature C (.IDX x)
  match i with
  | .LOOP bt _ => some (of bt).1
  | i => (blockType? i).map fun bt => (of bt).2

/-- The context of a function's body: "Locals, labels and return type are only used for validating instructions in function bodies, and are left empty elsewhere." "Labels are indexed in the order they appear in the
function body", those of an instruction before those in it. The body as a whole has a label for `return`, which is on the stack of labels and is none of those that are declared in it. -/
def bodyContext (C : Wasm.Context) (tu : TypeUse) (f? : Option Func) : Context :=
  let (ts, us) := signature C tu
  let own := match f? with
    | none => []
    | some f => f.locals.map fun l => LocalType.mk (if Validation.defaultable l.valtype then .SET else .UNSET) l.valtype
  { C with
    LOCALS := ts.map (LocalType.mk .SET) ++ own, LABELS := [us], RETURN := some us
    FUNCLABELS := match f? with
      | none => []
      | some f => (instrsOfEach f.expr).filterMap (labelType C) }

/-! ## Whether names fit -/

/-- Why names do not fit a module. -/
inductive Wrong where
  /-- There is nothing of this kind with this index. -/
  | index (what : String) (x : Nat)
  /-- What the index `x` stands for has nothing of this kind with the index `y`. -/
  | inner (what : String) (y : Nat) (whose : String) (x : Nat)
  | noStructure (x : Nat)
  | noFunctionType (x : Nat)
deriving DecidableEq, Repr

def Wrong.text : Wrong → String
  | .index what x => s!"there is no {what} {x}"
  | .inner what y whose x => s!"{whose} {x} has no {what} {y}"
  | .noStructure x => s!"type {x} is no structure"
  | .noFunctionType x => s!"type {x} is no function type"

/-- What is named that is not among so many things. -/
def outside (what : String) (size : Nat) (o : Option NameMap) : List Wrong :=
  (o.getD []).filterMap fun a => if a.1.toNat < size then none else some (.index what a.1.toNat)

/-- The same for names that are grouped. `sizes` has for each group how many things are in it, or nothing where it is of another kind. -/
def outsideEach (what whose : String) (sizes : List (Option Nat)) (other : Nat → Wrong) (o : Option IndirectNameMap) : List Wrong :=
  (o.getD []).flatMap fun a => match sizes[a.1.toNat]? with
    | none => [.index whose a.1.toNat]
    | some none => [other a.1.toNat]
    | some (some k) => a.2.filterMap fun b => if b.1.toNat < k then none else some (.inner what b.1.toNat whose a.1.toNat)

def Within (size : Nat) (o : Option NameMap) : Prop := ∀ m ∈ o, ∀ a ∈ m, a.1.toNat < size

def WithinEach (sizes : List (Option Nat)) (o : Option IndirectNameMap) : Prop :=
  ∀ m ∈ o, ∀ a ∈ m, ∃ k, sizes[a.1.toNat]? = some (some k) ∧ ∀ b ∈ a.2, b.1.toNat < k

/-- How many fields each type has, if it is a structure: field names are "grouped by the type indices of their respective structure types". -/
def fieldCounts (C : Wasm.Context) : List (Option Nat) := C.TYPES.map fun dt => match Types.expand dt with
  | some (.STRUCT fts) => some fts.length
  | _ => none

/-- How many parameters each type has, if it is one of functions. "This section only applies to function types, not type uses." -/
def parameterCounts (C : Wasm.Context) : List (Option Nat) := C.TYPES.map fun dt => match Types.expand dt with
  | some (.FUNC ts _) => some ts.length
  | _ => none

/-- How many locals each function has. "This includes the function's parameters, and can therefore be used for both defined and imported functions." -/
def localCounts (C : Wasm.Context) (m : Module) : List (Option Nat) := (functions m).map fun (tu, f?) => some (bodyContext C tu f?).LOCALS.length

/-- How many labels each function has, "corresponding to `C.FUNCLABELS`". -/
def labelCounts (C : Wasm.Context) (m : Module) : List (Option Nat) := (functions m).map fun (tu, f?) => some (bodyContext C tu f?).FUNCLABELS.length

def tagParameterCounts (C : Wasm.Context) (m : Module) : List (Option Nat) := (tags m).map fun tu => some (signature C tu).1.length

/-- Everything that a name section names and the module does not have, in the order of the subsections. -/
def wrongs (m : Module) (n : NameSection) : List Wrong :=
  let C := moduleContext m
  outside "function" C.FUNCS.length n.functions ++ outsideEach "local" "function" (localCounts C m) (.index "function") n.locals ++
    outsideEach "label" "function" (labelCounts C m) (.index "function") n.labels ++ outside "type" C.TYPES.length n.types ++ outside "table" C.TABLES.length n.tables ++
    outside "memory" C.MEMS.length n.memories ++ outside "global" C.GLOBALS.length n.globals ++ outside "element segment" C.ELEMS.length n.elems ++
    outside "data segment" C.DATAS.length n.datas ++ outsideEach "field" "type" (fieldCounts C) .noStructure n.fields ++ outside "tag" C.TAGS.length n.tags ++
    outsideEach "parameter" "type" (parameterCounts C) .noFunctionType n.parameters ++ outsideEach "parameter" "tag" (tagParameterCounts C m) (.index "tag") n.tagParameters

/-- A name section names only what the context of the module has. -/
structure Fits (m : Module) (n : NameSection) : Prop where
  functions : Within (moduleContext m).FUNCS.length n.functions
  locals : WithinEach (localCounts (moduleContext m) m) n.locals
  labels : WithinEach (labelCounts (moduleContext m) m) n.labels
  types : Within (moduleContext m).TYPES.length n.types
  tables : Within (moduleContext m).TABLES.length n.tables
  memories : Within (moduleContext m).MEMS.length n.memories
  globals : Within (moduleContext m).GLOBALS.length n.globals
  elems : Within (moduleContext m).ELEMS.length n.elems
  datas : Within (moduleContext m).DATAS.length n.datas
  fields : WithinEach (fieldCounts (moduleContext m)) n.fields
  tags : Within (moduleContext m).TAGS.length n.tags
  parameters : WithinEach (parameterCounts (moduleContext m)) n.parameters
  tagParameters : WithinEach (tagParameterCounts (moduleContext m) m) n.tagParameters

theorem outside_iff {what : String} {size : Nat} {o : Option NameMap} : outside what size o = [] ↔ Within size o := by
  unfold outside Within
  cases o with
  | none => simp
  | some m =>
    simp only [Option.getD_some, List.filterMap_eq_nil_iff, Option.mem_def, Option.some.injEq, forall_eq']
    refine forall_congr' fun a => forall_congr' fun _ => ?_
    split <;> simp_all

theorem outsideEach_iff {what whose : String} {sizes : List (Option Nat)} {other : Nat → Wrong} {o : Option IndirectNameMap} :
    outsideEach what whose sizes other o = [] ↔ WithinEach sizes o := by
  unfold outsideEach WithinEach
  cases o with
  | none => simp
  | some m =>
    simp only [Option.getD_some, List.flatMap_eq_nil_iff, Option.mem_def, Option.some.injEq, forall_eq']
    refine forall_congr' fun a => forall_congr' fun _ => ?_
    split
    · next e => simp [e]
    · next e => simp [e]
    · next k e =>
      simp only [e, Option.some.injEq, exists_eq_left', List.filterMap_eq_nil_iff]
      refine forall_congr' fun b => forall_congr' fun _ => ?_
      split <;> simp_all

/-- What is the first that does not fit. -/
def check (m : Module) (n : NameSection) : Except Wrong Unit := match wrongs m n with
  | [] => .ok ()
  | w :: _ => .error w

/-- spec 016 FR17: names are accepted exactly where the module has everything that they name. -/
theorem check_iff {m : Module} {n : NameSection} : check m n = .ok () ↔ Fits m n := by
  have : check m n = .ok () ↔ wrongs m n = [] := by unfold check; split <;> simp_all
  rw [this]
  simp only [wrongs, List.append_eq_nil_iff, outside_iff, outsideEach_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩, j⟩, k⟩, l⟩, o⟩
    exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, o⟩
  · rintro ⟨a, b, c, d, e, f, g, h, i, j, k, l, o⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩, j⟩, k⟩, l⟩, o⟩

/-! ## The names in the bytes of a module -/

/-- What is wrong with a name section. A module with one that is wrong is still that module: "Such sections or annotations do not contribute to, or otherwise affect, the WebAssembly semantics". -/
inductive Problem where
  /-- Its bytes are none, from this place of its contents on. -/
  | malformed (why : Malformed) (place : Nat)
  | invalid (why : Wrong)
deriving DecidableEq, Repr

/-- What the contents of a name section say of a module. -/
def ofContents (m : Module) (contents : ByteArray) : Except Problem NameSection := match nameData contents 0 with
  | .fail why place => .error (.malformed why place)
  | .ok n _ => match check m n with
    | .ok _ => .ok n
    | .error why => .error (.invalid why)

/-- spec 016 FR2, FR17: names are given exactly where the grammar derives them from the contents, and the module has everything that they name. -/
theorem ofContents_iff {m : Module} {a : ByteArray} {n : NameSection} : ofContents m a = .ok n ↔ Bnamedata a.data.toList n ∧ Fits m n := by
  rw [← nameData_iff, ← check_iff]
  unfold ofContents
  constructor
  · intro h
    split at h
    · cases h
    · next n' j e =>
      split at h
      · next c =>
        obtain rfl := Except.ok.inj h
        exact ⟨nameData_end e ▸ e, c⟩
      · cases h
  · rintro ⟨e, c⟩
    simp only [e, c]

/-- Each name section in the bytes of a module: "The name section should appear only once in a module", and nobody has to refuse one that has more. -/
def ofBytes (m : Module) (bytes : ByteArray) : List (Except Problem NameSection) := (Limit.sectionsOf bytes bytes.size 8).filterMap fun (id, i, j) =>
  let contents := bytes.extract i j
  if id = 0 then match Binary.name contents 0 with
    | .ok nm _ => if nm = "name".toList then some (ofContents m contents) else none
    | .fail _ _ => none
  else none

end Wasm.Extended
