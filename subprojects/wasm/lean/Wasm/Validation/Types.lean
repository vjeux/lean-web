import Std.Data.HashSet
import Wasm.Features
import Wasm.Matching

/-!
# Validation of types

Every type is closed when it is found valid, so that the rest of validation compares definitions and never looks an index up again. Each refusal has a name for the condition that failed (spec 016 FR9, FR12).
-/

namespace Wasm.Validation

open Types

/-- The condition that a module does not meet. -/
inductive Invalid where
  /-- What an instruction takes, or a block has at its end, and what is on the stack. -/
  | operands (wanted there : List ValType)
  /-- A block ends with these results, and more than them is on the stack. -/
  | leftOver (wanted there : List ValType)
  /-- Another type than the one that is needed. -/
  | mismatch (what : String)
  | unknown (what : String) (index : Nat)
  | constant
  | alignment
  | offset
  | lane
  | arity
  | uninitialized (x : Nat)
  | undeclared (x : Nat)
  | immutable (what : String)
  | arrayTypes
  | arrayContent
  | supertypes
  | forward (x : Nat)
  | subtype (x : Nat)
  | minimum
  | memorySize
  | tableSize
  | tagResults
  | start
  | exported (name : Name)
  /-- An atomic access whose alignment is not its width. -/
  | atomicAlignment
  /-- A shared memory without a greatest size. -/
  | noMaximum
  /-- A `rethrow` whose label is not that of a clause. -/
  | noCatch (l : Nat)
  /-- Something of a proposal that is off. -/
  | needs (p : Proposal)
  /-- What a module with legacy instructions for exceptions cannot have beside them. -/
  | legacyBeside (what : String)
deriving DecidableEq

/-! ## Words -/

/-- An instruction that takes a value where there is none. -/
def Invalid.nothing : Invalid := .mismatch "a value is needed, and the stack is empty"

def heapText : HeapType → String
  | .ANY => "any" | .EQ => "eq" | .I31 => "i31" | .STRUCT => "struct" | .ARRAY => "array" | .NONE => "none" | .FUNC => "func" | .NOFUNC => "nofunc"
  | .EXN => "exn" | .NOEXN => "noexn" | .EXTERN => "extern" | .NOEXTERN => "noextern" | .BOT => "bot" | .IDX x => toString x.toNat
  | .DEF rt i => match expand ⟨rt, i⟩ with
    | some (.STRUCT _) => "(struct …)"
    | some (.ARRAY _) => "(array …)"
    | _ => "(func …)"
  | .REC n => s!"rec.{n}"

def valText : ValType → String
  | .I32 => "i32" | .I64 => "i64" | .F32 => "f32" | .F64 => "f64" | .V128 => "v128" | .BOT => "bot"
  | .REF null? ht => s!"(ref {if null?.isSome then "null " else ""}{heapText ht})"

/-- Types in a row. Of many only the first ones are shown: an instruction can ask for millions of them. -/
def listText (ts : List ValType) : String :=
  let shown := (ts.take 20).map valText
  "[" ++ " ".intercalate (if ts.length ≤ 20 then shown else shown ++ [s!"and {ts.length - 20} more"]) ++ "]"

instance : Repr ValType := ⟨fun t _ => .text (valText t)⟩
instance : Repr (List ValType) := ⟨fun ts _ => .text (listText ts)⟩

deriving instance Repr for Invalid

/-- What is wrong, in words. -/
def Invalid.text : Invalid → String
  | .operands wanted there => s!"{listText wanted} is needed, and {listText there} is there"
  | .leftOver wanted there => s!"a block ends with {listText wanted}, and {listText there} is there"
  | .mismatch what => what
  | .unknown what i => s!"there is no {what} {i}"
  | .constant => "a constant expression does not have this instruction"
  | .alignment => "an alignment is larger than what is read or written"
  | .offset => "an offset is no address of its memory"
  | .lane => "the vector does not have this lane"
  | .arity => "a selection has a list of types that is not one type"
  | .uninitialized x => s!"local {x} has no value here"
  | .undeclared x => s!"function {x} is referred to, and nothing outside of the functions names it"
  | .immutable what => s!"the {what} cannot be changed"
  | .arrayTypes => "the elements of one array are none of the other"
  | .arrayContent => "the elements of the array are references"
  | .supertypes => "a type has two supertypes"
  | .forward x => s!"type {x} is a supertype before it is defined"
  | .subtype x => s!"type {x} does not match its supertype"
  | .minimum => "a minimum is above its maximum"
  | .memorySize => "a memory cannot have so many pages"
  | .tableSize => "a table cannot have so many entries"
  | .tagResults => "the type of a tag has results"
  | .start => "the start function has parameters or results"
  | .exported name => s!"{String.ofList name} is exported twice"
  | .atomicAlignment => "the alignment of an atomic access is not its width"
  | .noMaximum => "a shared memory has no maximum"
  | .noCatch l => s!"label {l} is not that of a catch clause"
  | .needs p => s!"the module needs {p.text}"
  | .legacyBeside what => s!"a module with legacy instructions for exceptions has {what}"

instance : ToString Invalid := ⟨Invalid.text⟩

abbrev V := Except Invalid

/-! ## The context -/

/-- What instructions are checked in: closed types, and what each index stands for. -/
structure Context where
  types : Array DefType := #[]
  shapes : Array CompType := #[]
  /-- The parameters of each tag. -/
  tags : Array (List ValType) := #[]
  globals : Array GlobalType := #[]
  mems : Array MemType := #[]
  tables : Array TableType := #[]
  funcs : Array (DefType × List ValType × List ValType) := #[]
  datas : Nat := 0
  elems : Array RefType := #[]
  /-- The functions that `ref.func` can name. -/
  refs : Std.HashSet Nat := {}
  locals : Array ValType := #[]
  labels : List (List ValType) := []
  /-- For each label of a clause of a legacy `try`, how many labels are around it. -/
  catches : List Nat := []
  results : Option (List ValType) := none

def look {α : Type} (what : String) (xs : Array α) (x : Idx) : V α := match xs[x.toNat]? with
  | some a => .ok a
  | none => .error (.unknown what x.toNat)

/-- An index in a type that is defined nowhere. -/
def missing (ts : Array DefType) : HeapType → Option Nat
  | .IDX x => if x.toNat < ts.size then none else some x.toNat
  | _ => none

def heaptype (C : Context) (ht : HeapType) : V HeapType := match closeHeap C.types ht with
  | some ht => .ok ht
  | none => .error (.unknown "type" ((missing C.types ht).getD 0))

def reftype (C : Context) (rt : RefType) : V RefType := do pure (.REF rt.null? (← heaptype C rt.heaptype))

def valtype (C : Context) : ValType → V ValType
  | .REF null? ht => do pure (.REF null? (← heaptype C ht))
  | t => .ok t

/-- The parameters and results of the function type `x`. -/
def functype (C : Context) (x : Idx) : V (List ValType × List ValType) := do
  match ← look "type" C.shapes x with
  | .FUNC ts us => pure (ts, us)
  | _ => throw (.mismatch s!"type {x.toNat} is no function type")

def structtype (C : Context) (x : Idx) : V (List FieldType) := do
  match ← look "type" C.shapes x with
  | .STRUCT fts => pure fts
  | _ => throw (.mismatch s!"type {x.toNat} is no structure type")

def arraytype (C : Context) (x : Idx) : V FieldType := do
  match ← look "type" C.shapes x with
  | .ARRAY ft => pure ft
  | _ => throw (.mismatch s!"type {x.toNat} is no array type")

/-- A reference to a value of the type `x`. -/
def refTo (C : Context) (x : Idx) (null? : Option Null) : V ValType := do pure (.REF null? (← look "type" C.types x).toHeapType)

/-! ## Definitions of types -/

/-- The heap types in a composite type. -/
def heapsOf : CompType → List HeapType
  | .STRUCT fts => fts.filterMap fun | .mk _ zt => ofStorage zt
  | .ARRAY (.mk _ zt) => (ofStorage zt).toList
  | .FUNC ts us => (ts ++ us).filterMap ofValue
where
  ofStorage : StorageType → Option HeapType
    | .REF _ ht => some ht
    | _ => none
  ofValue : ValType → Option HeapType
    | .REF _ ht => some ht
    | _ => none

/-- What a type of a group names is there: every index is one before the group's end. And it has one supertype at most, which stands before it. -/
def names (first size i : Nat) : SubType → V Unit
  | .SUB _ supers ct => do
    (heapsOf ct).forM fun
      | .IDX x => if x.toNat < size then pure () else throw (.unknown "type" x.toNat)
      | _ => pure ()
    if supers.length > 1 then throw .supertypes
    supers.forM fun
      | .IDX x => if size ≤ x.toNat then throw (.unknown "type" x.toNat) else if x.toNat < first + i then pure () else throw (.forward x.toNat)
      | _ => pure ()

/-- The type `y` is one of its supertype, which is not final. -/
def below (types : Array DefType) (shapes : Array CompType) (y : Nat) : SubType → V Unit
  | .SUB _ supers _ => supers.forM fun
    | .IDX x => match types[x.toNat]?.bind Spec.unrolldt, shapes[y]?, shapes[x.toNat]? with
      | some (.SUB none _ _), some a, some b => if matchesComp a b then pure () else throw (.subtype y)
      | _, _, _ => throw (.subtype y)
    | _ => pure ()

/-- `Type_ok`: the context with the types of a recursive type. -/
def addTypes (C : Context) (rt : RecType) : V Context := do
  let .REC sts := rt
  let first := C.types.size
  let size := first + sts.length
  -- An index has 32 bits, and the rule for a group has one behind its last type, too.
  if 2 ^ 32 ≤ size then throw (.unknown "type" size)
  sts.zipIdx.forM fun (st, i) => names first size i st
  match addType C.types rt with
  | none => throw (.unknown "type" size)
  | some types => match (types.extract first types.size).mapM expand with
    | none => throw (.unknown "type" size)
    | some shapes =>
      let shapes := C.shapes ++ shapes
      sts.zipIdx.forM fun (st, i) => below types shapes (first + i) st
      pure { C with types := types, shapes := shapes }

/-! ## External types -/

/-- `Limits_ok` -/
def limits (lim : Limits) (most : Nat) (why : Invalid) : V Unit := do
  let n := lim.u64.toNat
  if n > most then throw why
  match lim.u64? with
  | none => pure ()
  | some m => if m.toNat > most then throw why else if n > m.toNat then throw .minimum else pure ()

def globaltype (C : Context) (gt : GlobalType) : V GlobalType := do pure (.mk gt.mut? (← valtype C gt.valtype))

def memtype (mt : MemType) : V MemType := do
  limits mt.limits (2 ^ (Spec.size mt.addrtype.toNumType - 16)) .memorySize
  if mt.share?.isSome ∧ mt.limits.u64?.isNone then throw .noMaximum
  pure mt

def tabletype (C : Context) (tt : TableType) : V TableType := do
  limits tt.limits (2 ^ Spec.size tt.addrtype.toNumType - 1) .tableSize
  pure (.mk tt.addrtype tt.limits (← reftype C tt.reftype))

/-- The index of a type use, which a module has everywhere. -/
def useIndex : TypeUse → Idx
  | .IDX x => x
  | _ => 0

/-- `Tagtype_ok`: a tag has no results. -/
def tagtype (C : Context) (tu : TagType) : V (DefType × List ValType) := do
  let (ts, us) ← functype C (useIndex tu)
  if us.isEmpty then pure (← look "type" C.types (useIndex tu), ts) else throw .tagResults

/-- With the import or definition of something of an external type, and that type closed. -/
def addExtern (C : Context) : ExternType → V (Context × ExternType)
  | .TAG tu => do let (dt, ts) ← tagtype C tu; pure ({ C with tags := C.tags.push ts }, .TAG dt.toTypeUse)
  | .GLOBAL gt => do let gt ← globaltype C gt; pure ({ C with globals := C.globals.push gt }, .GLOBAL gt)
  | .MEM mt => do let mt ← memtype mt; pure ({ C with mems := C.mems.push mt }, .MEM mt)
  | .TABLE tt => do let tt ← tabletype C tt; pure ({ C with tables := C.tables.push tt }, .TABLE tt)
  | .FUNC tu => do
    let (ts, us) ← functype C (useIndex tu)
    let dt ← look "type" C.types (useIndex tu)
    pure ({ C with funcs := C.funcs.push (dt, ts, us) }, .FUNC dt.toTypeUse)

end Wasm.Validation
