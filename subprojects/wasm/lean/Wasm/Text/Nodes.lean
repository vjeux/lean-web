import Std.Data.HashSet
import Wasm.Gen.Keywords
import Wasm.Text.Literals

/-!
# The nodes of a text, and its types

The tokens of a text are brackets with what is in them. The parser reads such trees, so that a bracket has its end before anybody asks what is in it. Names are looked up in
the lists of a `Scope`, which are those of the document's identifier contexts (spec 016 FR2).
-/

namespace Wasm.Text

inductive Node where
  | atom (t : Token)
  /-- What is in brackets, with the source from the opening one on. -/
  | list (source : List Char) (nodes : List Node)

def Node.source : Node → List Char
  | .atom t => t.source
  | .list source _ => source

/-- The nodes of tokens, with those of each open bracket, the last ones first. -/
def nodesFrom : (open_ : List (List Char × List Node)) → (acc : List Node) → List Token → Except Fault (List Node)
  | [], acc, [] => .ok acc.reverse
  | (_, _) :: _, _, [] => .error ⟨.unexpectedToken "", []⟩
  | open_, acc, t :: ts => match t.kind with
    | .opening => nodesFrom ((t.source, acc) :: open_) [] ts
    | .closing => match open_ with
      | [] => .error ⟨.unexpectedToken ")", t.source⟩
      | (source, before) :: open_ => nodesFrom open_ (.list source acc.reverse :: before) ts
    | _ => nodesFrom open_ (.atom t :: acc) ts

/-- The names of a module, by their indices, with the definitions of its types: an identifier context without locals and labels. -/
structure Scope where
  types : List (Option Name) := []
  tags : List (Option Name) := []
  globals : List (Option Name) := []
  mems : List (Option Name) := []
  tables : List (Option Name) := []
  funcs : List (Option Name) := []
  datas : List (Option Name) := []
  elems : List (Option Name) := []
  fields : List (List (Option Name)) := []

/-- The definitions of the types so far. A type use without an index can add one. -/
structure Types where
  defs : Array (Option DefType) := #[]
  /-- Whether all of them are there. Until then nobody asks what a type is that is used by its index, since a later use can add it. -/
  settled : Bool := false

abbrev P := EStateM Fault Types

def fail {α : Type} (why : Malformed) (source : List Char) : P α := throw ⟨why, source⟩

/-- The words of the grammars. -/
def knownWords : Std.HashSet String := Std.HashSet.ofList keywords

/-- Whether a word is one that the grammars have: a keyword, a number, or the offset or alignment of an access. -/
def isKnown (word : String) : Bool :=
  knownWords.contains word || isNumber word.toList || isPlace "offset=" || isPlace "align="
where
  isPlace (pre : String) : Bool := word.startsWith pre && (nat? (word.toList.drop pre.length)).isSome

/-- What is wrong with a word that the grammars do not have. One that begins with `$` was to be an identifier. -/
def unknownWord (word : String) : Malformed :=
  match word.toList with
  | ['$'] => .emptyId
  | '$' :: cs => match string? cs with
    | some (bytes, []) => if (nameOf bytes).isNone then .utf8 else .emptyId
    | _ => .reserved word
  | _ => .reserved word

/-- What is wrong with a word that the grammar does not go on with. -/
def misplaced (word : String) : Malformed := if isKnown word then .unexpectedToken word else unknownWord word

/-- What stands there is not what the grammar goes on with. -/
def unexpected {α : Type} : List Node → P α
  | .atom ⟨text, .word, source⟩ :: _ => fail (misplaced text) source
  | .atom t :: _ => fail (.unexpectedToken t.text) t.source
  | .list source _ :: _ => fail (.unexpectedToken "(") source
  | [] => fail (.unexpectedToken "") []

mutual
/-- The first word in a node that is none of the grammars': "any token that does not fall into any of the other categories is considered *reserved*, and cannot occur in source text" (`text/lexical.rst`). -/
def Node.reserved? : Node → Option Token
  | .atom t => match t.kind with
    | .word => if isKnown t.text then none else some t
    | _ => none
  | .list _ nodes => reservedIn? nodes
def reservedIn? : List Node → Option Token
  | [] => none
  | n :: ns => match n.reserved? with
    | some t => some t
    | none => reservedIn? ns
end

/-- Nothing may be left. -/
def done : List Node → P Unit
  | [] => pure ()
  | nodes => unexpected nodes

/-- What is in brackets whose first word is this one, and what stands behind them. -/
def group? (word : String) : List Node → Option (List Node × List Node)
  | .list _ (.atom t :: inside) :: rest => if t.text = word then some (inside, rest) else none
  | _ => none

/-- An identifier, if one stands there. -/
def id? : List Node → Option Name × List Node
  | .atom ⟨_, .id name, _⟩ :: rest => (some name, rest)
  | nodes => (none, nodes)

/-- A string that is a name, `Tname`. -/
def name : List Node → P (Name × List Node)
  | .atom ⟨_, .string bytes, source⟩ :: rest => match nameOf bytes with
    | some name => pure (name, rest)
    | none => fail .utf8 source
  | nodes => unexpected nodes

/-- Whether an index stands there: an identifier or a natural number. -/
def isIndex : List Node → Bool
  | .atom ⟨_, .id _, _⟩ :: _ => true
  | .atom ⟨text, .word, _⟩ :: _ => (nat? text.toList).isSome
  | _ => false

/-- `TuN` -/
def natural (N : Nat) : List Node → P (uN N × List Node)
  | .atom ⟨text, .word, source⟩ :: rest => match unsigned? N text.toList with
    | some (some n) => pure (n, rest)
    | some none => fail (.indexRange N) source
    | none => fail (misplaced text) source
  | nodes => unexpected nodes

/-- `Tidx_`: a number, or the place of a name among those that are given. -/
def index (what : String) (names : List (Option Name)) (nodes : List Node) : P (Idx × List Node) :=
  match nodes with
  | .atom ⟨_, .id name, source⟩ :: rest => match names.findIdx? (· == some name) with
    | some i => if i < 2 ^ 32 then pure (BitVec.ofNat 32 i, rest) else fail (.indexRange 32) source
    | none => fail (.unknown what (String.ofList name)) source
  | nodes => natural 32 nodes

def Scope.index (s : Scope) (locals labels : List (Option Name)) : Space → List Node → P (Idx × List Node)
  | .typeidx => Text.index "type" s.types
  | .tagidx => Text.index "tag" s.tags
  | .globalidx => Text.index "global" s.globals
  | .memidx => Text.index "memory" s.mems
  | .tableidx => Text.index "table" s.tables
  | .funcidx => Text.index "function" s.funcs
  | .dataidx => Text.index "data segment" s.datas
  | .elemidx => Text.index "element segment" s.elems
  | .localidx => Text.index "local" locals
  | .labelidx => Text.index "label" labels

/-! ## Types -/

def absheaptype? : String → Option HeapType
  | "any" => some .ANY | "eq" => some .EQ | "i31" => some .I31 | "struct" => some .STRUCT | "array" => some .ARRAY | "none" => some .NONE
  | "func" => some .FUNC | "nofunc" => some .NOFUNC | "exn" => some .EXN | "noexn" => some .NOEXN | "extern" => some .EXTERN | "noextern" => some .NOEXTERN
  | _ => none

/-- The short forms of reference types. -/
def shortRef? : String → Option RefType
  | "anyref" => some Spec.ANYREF | "eqref" => some Spec.EQREF | "i31ref" => some Spec.I31REF | "structref" => some Spec.STRUCTREF | "arrayref" => some Spec.ARRAYREF | "nullref" => some Spec.NULLREF
  | "funcref" => some Spec.FUNCREF | "nullfuncref" => some Spec.NULLFUNCREF | "exnref" => some Spec.EXNREF | "nullexnref" => some Spec.NULLEXNREF
  | "externref" => some Spec.EXTERNREF | "nullexternref" => some Spec.NULLEXTERNREF
  | _ => none

def heaptype (s : Scope) (nodes : List Node) : P (HeapType × List Node) :=
  match nodes with
  | .atom ⟨text, .word, _⟩ :: rest => match absheaptype? text with
    | some ht => pure (ht, rest)
    | none => do let (x, rest) ← index "type" s.types nodes; pure (.IDX x, rest)
  | _ => do let (x, rest) ← index "type" s.types nodes; pure (.IDX x, rest)

/-- A reference type, if one stands there. -/
def reftype? (s : Scope) (nodes : List Node) : P (Option (RefType × List Node)) :=
  match nodes with
  | .atom ⟨text, .word, _⟩ :: rest => pure ((shortRef? text).map (·, rest))
  | .list _ (.atom ⟨"ref", .word, _⟩ :: inside) :: rest => do
    let (null?, inside) := match inside with
      | .atom ⟨"null", .word, _⟩ :: inside => (some Null.NULL, inside)
      | inside => (none, inside)
    let (ht, more) ← heaptype s inside
    done more
    pure (some (.REF null? ht, rest))
  | _ => pure none

def reftype (s : Scope) (nodes : List Node) : P (RefType × List Node) := do
  match ← reftype? s nodes with
  | some out => pure out
  | none => unexpected nodes

/-- A value type, if one stands there. -/
def valtype? (s : Scope) (nodes : List Node) : P (Option (ValType × List Node)) := do
  match nodes with
  | .atom ⟨"i32", .word, _⟩ :: rest => pure (some (.I32, rest))
  | .atom ⟨"i64", .word, _⟩ :: rest => pure (some (.I64, rest))
  | .atom ⟨"f32", .word, _⟩ :: rest => pure (some (.F32, rest))
  | .atom ⟨"f64", .word, _⟩ :: rest => pure (some (.F64, rest))
  | .atom ⟨"v128", .word, _⟩ :: rest => pure (some (.V128, rest))
  | _ => pure ((← reftype? s nodes).map fun (rt, rest) => (rt.toValType, rest))

def valtype (s : Scope) (nodes : List Node) : P (ValType × List Node) := do
  match ← valtype? s nodes with
  | some out => pure out
  | none => unexpected nodes

/-- As many as there are, up to the end. -/
def allOf {α : Type} (read : List Node → P (α × List Node)) : (fuel : Nat) → (acc : List α) → List Node → P (List α)
  | _, acc, [] => pure acc.reverse
  | 0, _, nodes => unexpected nodes
  | n + 1, acc, nodes => do let (x, rest) ← read nodes; allOf read n (x :: acc) rest

def valtypes (s : Scope) (nodes : List Node) : P (List ValType) := allOf (valtype s) nodes.length [] nodes

def storagetype (s : Scope) (nodes : List Node) : P (StorageType × List Node) := do
  match nodes with
  | .atom ⟨"i8", .word, _⟩ :: rest => pure (.I8, rest)
  | .atom ⟨"i16", .word, _⟩ :: rest => pure (.I16, rest)
  | _ =>
    let (t, rest) ← valtype s nodes
    pure (match t with
      | .I32 => .I32 | .I64 => .I64 | .F32 => .F32 | .F64 => .F64 | .V128 => .V128 | .REF null? ht => .REF null? ht | .BOT => .BOT, rest)

/-- A type, or `(mut …)` around it. -/
def mutable {α : Type} (read : List Node → P (α × List Node)) (nodes : List Node) : P (Option Mut × α × List Node) := do
  match group? "mut" nodes with
  | some (inside, rest) => do let (t, more) ← read inside; done more; pure (some .MUT, t, rest)
  | none => do let (t, rest) ← read nodes; pure (none, t, rest)

def fieldtype (s : Scope) (nodes : List Node) : P (FieldType × List Node) := do
  let (m, zt, rest) ← mutable (storagetype s) nodes
  pure (.mk m zt, rest)

/-- Groups like `(param $x i32)` and `(param i32 i32)`, as many as there are: a name goes with one type. -/
def groups {α : Type} (word : String) (read : List Node → P (α × List Node)) : (fuel : Nat) → (acc : List (α × Option Name)) → List Node → P (List (α × Option Name) × List Node)
  | 0, acc, nodes => pure (acc.reverse, nodes)
  | n + 1, acc, nodes => match group? word nodes with
    | none => pure (acc.reverse, nodes)
    | some (inside, rest) => match id? inside with
      | (some x, inside) => do let (t, more) ← read inside; done more; groups word read n ((t, some x) :: acc) rest
      | (none, inside) => do let ts ← allOf read inside.length [] inside; groups word read n ((ts.map (·, none)).reverse ++ acc) rest

/-- The parameters and results that stand there. -/
def signature (s : Scope) (nodes : List Node) : P (List (ValType × Option Name) × List ValType × List Node) := do
  let (params, rest) ← groups "param" (valtype s) nodes.length [] nodes
  let (results, rest') ← groups "result" (valtype s) rest.length [] rest
  if results.any (·.2.isSome) then unexpected rest
  -- No parameters come behind the results.
  else if (group? "param" rest').isSome then unexpected rest'
  else pure (params, results.map (·.1), rest')

/-- A list of the grammars has less than 2^32 elements (`Tlist`). -/
def few {α : Type} (xs : List α) (nodes : List Node) : P Unit := if xs.length < 2 ^ 32 then pure () else fail (.indexRange 32) ((nodes.head?.map Node.source).getD [])

/-- `Tcomptype_`, with the names of the fields. -/
def comptype (s : Scope) (nodes : List Node) : P (CompType × List (Option Name)) := do
  match nodes with
  | [.list _ (.atom ⟨"struct", .word, _⟩ :: inside)] => do
    let (fields, rest) ← groups "field" (fieldtype s) inside.length [] inside
    done rest
    few fields nodes
    pure (.STRUCT (fields.map (·.1)), fields.map (·.2))
  | [.list _ (.atom ⟨"array", .word, _⟩ :: inside)] => do
    let (ft, rest) ← fieldtype s inside
    done rest
    pure (.ARRAY ft, [])
  | [.list _ (.atom ⟨"func", .word, _⟩ :: inside)] => do
    let (params, results, rest) ← signature s inside
    done rest
    few params nodes
    few results nodes
    pure (.FUNC (params.map (·.1)) results, [])
  | nodes => unexpected nodes

/-- The indices in front of what is no index. -/
def supertypes (s : Scope) : (fuel : Nat) → (acc : List TypeUse) → List Node → P (List TypeUse × List Node)
  | 0, acc, nodes => pure (acc.reverse, nodes)
  | n + 1, acc, nodes => if isIndex nodes then do let (x, rest) ← index "type" s.types nodes; supertypes s n (.IDX x :: acc) rest else pure (acc.reverse, nodes)

/-- `Tsubtype_`: a type without `(sub …)` is final and has no supertype. -/
def subtype (s : Scope) (nodes : List Node) : P SubType := do
  match nodes with
  | [.list _ (.atom ⟨"sub", .word, _⟩ :: inside)] => do
    let (final?, inside) := match inside with
      | .atom ⟨"final", .word, _⟩ :: inside => (some Final.FINAL, inside)
      | inside => (none, inside)
    let (supers, inside) ← supertypes s inside.length [] inside
    few supers nodes
    pure (.SUB final? supers (← comptype s inside).1)
  | nodes => pure (.SUB (some .FINAL) [] (← comptype s nodes).1)

/-- The names of the fields of a type definition, whatever its types are. -/
def fieldNames : (fuel : Nat) → List Node → List (Option Name)
  | 0, _ => []
  | n + 1, nodes => match nodes.getLast? with
    | some (.list _ (.atom ⟨"sub", .word, _⟩ :: inside)) => fieldNames n inside
    | some (.list _ (.atom ⟨"struct", .word, _⟩ :: inside)) => inside.flatMap fun
      | .list _ (.atom ⟨"field", .word, _⟩ :: inside) => match id? inside with
        | (some x, _) => [some x]
        | (none, inside) => inside.map fun _ => none
      | _ => []
    | _ => []

/-- `Taddrtype` -/
def addrtype : List Node → AddrType × List Node
  | .atom ⟨"i32", .word, _⟩ :: rest => (.I32, rest)
  | .atom ⟨"i64", .word, _⟩ :: rest => (.I64, rest)
  | nodes => (.I32, nodes)

/-- `Tlimits` -/
def limits (nodes : List Node) : P (Limits × List Node) := do
  let (n, rest) ← natural 64 nodes
  match rest with
  | .atom ⟨text, .word, _⟩ :: _ => if (nat? text.toList).isSome then do let (m, rest) ← natural 64 rest; pure (⟨n, some m⟩, rest) else pure (⟨n, none⟩, rest)
  | _ => pure (⟨n, none⟩, rest)

def globaltype (s : Scope) (nodes : List Node) : P (GlobalType × List Node) := do
  let (m, t, rest) ← mutable (valtype s) nodes
  pure (.mk m t, rest)

def memtype (nodes : List Node) : P (MemType × List Node) := do
  let (at_, rest) := addrtype nodes
  let (lim, rest) ← limits rest
  match rest with
  | .atom ⟨"shared", .word, _⟩ :: rest => pure (.PAGE at_ lim (some .SHARED), rest)
  | _ => pure (.PAGE at_ lim none, rest)

def tabletype (s : Scope) (nodes : List Node) : P (TableType × List Node) := do
  let (at_, rest) := addrtype nodes
  let (lim, rest) ← limits rest
  let (rt, rest) ← reftype s rest
  pure (.mk at_ lim rt, rest)

/-! ## Type uses -/

/-- The definition of a function type that is final and alone in its group. -/
def alone (t_1s t_2s : List ValType) : DefType := .DEF (.REC [.SUB (some .FINAL) [] (.FUNC t_1s t_2s)]) 0

/-- The parameters and results of the type with this index, as it is written. -/
def functionAt (x : Idx) : P (Option (List ValType × List ValType)) := do
  match (← get).defs[x.toNat]? with
  | some (some (.DEF (.REC sts) i)) => pure (match sts[i]? with
    | some (.SUB _ _ (.FUNC t_1s t_2s)) => some (t_1s, t_2s)
    | _ => none)
  | _ => pure none

/-- "The smallest existing type index whose recursive type definition parses into a singular, final function type with the same parameters and results. If no such index exists, then a new recursive type of the same form
is inserted at the end of the module" (`text/types.rst`). -/
def implicit (t_1s t_2s : List ValType) : P Idx := do
  let defs := (← get).defs
  match defs.findIdx? (· == some (alone t_1s t_2s)) with
  | some i => if i < 2 ^ 32 then pure (BitVec.ofNat 32 i) else fail (.indexRange 32) []
  | none => do modify fun t => { t with defs := defs.push (some (alone t_1s t_2s)) }; pure (BitVec.ofNat 32 defs.size)

/-- The first name that is there twice. -/
def twice : List (Option Name) → Option Name
  | [] => none
  | some x :: xs => if xs.contains (some x) then some x else twice xs
  | none :: xs => twice xs

def unique (what : String) (names : List (Option Name)) (source : List Char) : P Unit :=
  match twice names with
  | some x => fail (.duplicate what (String.ofList x)) source
  | none => pure ()

/-- `Ttypeuse_`: the index, and the names of the parameters. -/
def typeuse (s : Scope) (nodes : List Node) : P (Idx × List (Option Name) × List Node) := do
  match group? "type" nodes with
  | some (inside, rest) => do
    let (x, more) ← index "type" s.types inside
    done more
    let (params, results, rest') ← signature s rest
    let source := (nodes.head?.map Node.source).getD []
    if !(← get).settled then pure (x, params.map (·.2), rest') else do
      let there ← functionAt x
      -- `(param)` stands for nothing, and is expanded before anybody compares.
      if params.isEmpty ∧ results.isEmpty then pure (x, List.replicate ((there.map (·.1.length)).getD 0) none, rest')
      else if (← get).defs.size ≤ x.toNat then fail (.unknown "type" (toString x.toNat)) source
      else if there = some (params.map (·.1), results) then pure (x, params.map (·.2), rest')
      else fail .inlineType source
  | none => do
    let (params, results, rest) ← signature s nodes
    pure (← implicit (params.map (·.1)) results, params.map (·.2), rest)

/-- Which index a local with a name has depends on how many parameters there are, so the type has to be one of a function. -/
def countable (x : Idx) (locals : List (Option Name)) (source : List Char) : P Unit := do
  if (← get).settled ∧ locals.any Option.isSome ∧ (← functionAt x).isNone then
    if (← get).defs.size ≤ x.toNat then fail (.unknown "type" (toString x.toNat)) source else fail .inlineType source

/-- A type use whose parameters have no names, as a call and a block have it. -/
def typeuseUnnamed (s : Scope) (nodes : List Node) : P (Idx × List Node) := do
  let (x, names, rest) ← typeuse s nodes
  if names.any Option.isSome then unexpected nodes else pure (x, rest)

/-- `Tblocktype_`: no index is needed for at most one result, also beside groups that stand for nothing. -/
def blocktype (s : Scope) (nodes : List Node) : P (BlockType × List Node) := do
  if (group? "type" nodes).isSome then do let (x, rest) ← typeuseUnnamed s nodes; pure (.IDX x, rest)
  else do
    let (params, results, rest) ← signature s nodes
    match params, results with
    | [], [] => pure (.RESULT none, rest)
    | [], [t] => pure (.RESULT (some t), rest)
    | _, _ => do let (x, rest) ← typeuseUnnamed s nodes; pure (.IDX x, rest)

end Wasm.Text
