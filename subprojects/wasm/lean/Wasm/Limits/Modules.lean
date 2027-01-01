import Wasm.Binary.Modules
import Wasm.Gen.ExecutionInstructions
import Wasm.Limits.Execution

/-!
# Implementation limitations

The document's appendix (`appendix/implementation.rst`) lists each dimension that an implementation may limit, and gives no number for any. Here each is a
constructor with the document's words, a function says how much of it there is, and `Allowed` has the most that is allowed, which is nothing by default (spec 016 FR13). The numbers of an engine or of the JS API are values of this type.
-/

namespace Wasm

namespace Limit

/-- "An implementation may impose restrictions on the following dimensions of a module" (Syntactic Limits, Structure). -/
inductive Structure where
  /-- "the number of types in a module": of its type indices, so each sub type of a group counts. -/
  | types
  /-- "the number of functions in a module, including imports" -/
  | functions
  /-- "the number of tables in a module, including imports" -/
  | tables
  /-- "the number of memories in a module, including imports" -/
  | memories
  /-- "the number of globals in a module, including imports" -/
  | globals
  /-- "the number of tags in a module, including imports" -/
  | tags
  /-- "the number of element segments in a module" -/
  | elementSegments
  /-- "the number of data segments in a module" -/
  | dataSegments
  /-- "the number of imports to a module" -/
  | imports
  /-- "the number of exports from a module" -/
  | exports
  /-- "the number of sub types in a recursive type" -/
  | subtypesOfGroup
  /-- "the subtyping depth of a sub type" -/
  | subtypingDepth
  /-- "the number of fields in a structure type" -/
  | fields
  /-- "the number of parameters in a function type" -/
  | parameters
  /-- "the number of results in a function type" -/
  | results
  /-- "the number of parameters in a block type" -/
  | blockParameters
  /-- "the number of results in a block type" -/
  | blockResults
  /-- "the number of locals in a function" -/
  | locals
  /-- "the number of instructions in a function body" -/
  | instructions
  /-- "the number of instructions in a structured control instruction" -/
  | instructionsOfBlock
  /-- "the number of structured control instructions in a function" -/
  | blocks
  /-- "the nesting depth of structured control instructions" -/
  | blockDepth
  /-- "the number of label indices in a br_table instruction" -/
  | tableLabels
  /-- "the number of instructions in a constant expression" -/
  | constantInstructions
  /-- "the number of instructions between a branch instruction and its target" -/
  | branchDistance
  /-- "the nesting depth of blocks between a branch instruction and its target" -/
  | branchDepth
  /-- "the length of the array in a array.new_fixed instruction" -/
  | fixedArray
  /-- "the length of an element segment" -/
  | elementSegment
  /-- "the length of a data segment" -/
  | dataSegment
  /-- "the length of a name": in bytes, by which the syntax bounds it, too. -/
  | name
  /-- "the range of characters in a name": the largest code point. -/
  | characters
deriving DecidableEq, Repr

/-- What it is, for a message. -/
def Structure.text : Structure → String
  | .types => "the number of types"
  | .functions => "the number of functions"
  | .tables => "the number of tables"
  | .memories => "the number of memories"
  | .globals => "the number of globals"
  | .tags => "the number of tags"
  | .elementSegments => "the number of element segments"
  | .dataSegments => "the number of data segments"
  | .imports => "the number of imports"
  | .exports => "the number of exports"
  | .subtypesOfGroup => "the number of types in a recursive type"
  | .subtypingDepth => "the depth of subtyping"
  | .fields => "the number of fields of a structure"
  | .parameters => "the number of parameters of a function type"
  | .results => "the number of results of a function type"
  | .blockParameters => "the number of parameters of a block"
  | .blockResults => "the number of results of a block"
  | .locals => "the number of locals of a function"
  | .instructions => "the number of instructions of a function"
  | .instructionsOfBlock => "the number of instructions in a block"
  | .blocks => "the number of blocks in a function"
  | .blockDepth => "the number of blocks in one another"
  | .tableLabels => "the number of labels of a br_table"
  | .constantInstructions => "the number of instructions of a constant expression"
  | .branchDistance => "the number of instructions between a branch and its target"
  | .branchDepth => "the number of blocks between a branch and its target"
  | .fixedArray => "the length of an array in an array.new_fixed"
  | .elementSegment => "the length of an element segment"
  | .dataSegment => "the length of a data segment"
  | .name => "the length of a name"
  | .characters => "the code point of a character in a name"

/-! ## How much a module has -/

mutual
/-- An instruction and all of those in it, in the order in which they are written. -/
def instrsOf : Instr → List Instr
  | .BLOCK bt is => .BLOCK bt is :: instrsOfEach is
  | .LOOP bt is => .LOOP bt is :: instrsOfEach is
  | .IF_ELSE bt is js => .IF_ELSE bt is js :: (instrsOfEach is ++ instrsOfEach js)
  | .TRY_TABLE bt cs is => .TRY_TABLE bt cs is :: instrsOfEach is
  | .TRY bt is cs => .TRY bt is cs :: (instrsOfEach is ++ instrsOfClauses cs)
  | .TRY_DELEGATE bt is l => .TRY_DELEGATE bt is l :: instrsOfEach is
  | i => [i]
def instrsOfEach : List Instr → List Instr
  | [] => []
  | i :: is => instrsOf i ++ instrsOfEach is
def instrsOfClauses : List Clause → List Instr
  | [] => []
  | .CATCH _ is :: cs => instrsOfEach is ++ instrsOfClauses cs
  | .CATCH_ALL is :: cs => instrsOfEach is ++ instrsOfClauses cs
end

/-- The type of a structured control instruction. -/
def blockType? : Instr → Option BlockType
  | .BLOCK bt _ | .LOOP bt _ | .IF_ELSE bt _ _ | .TRY_TABLE bt _ _ | .TRY bt _ _ | .TRY_DELEGATE bt _ _ => some bt
  | _ => none

mutual
def depthOf : Instr → Nat
  | .BLOCK _ is | .LOOP _ is | .TRY_TABLE _ _ is | .TRY_DELEGATE _ is _ => depthOfEach is + 1
  | .IF_ELSE _ is js => max (depthOfEach is) (depthOfEach js) + 1
  | .TRY _ is cs => max (depthOfEach is) (depthOfClauses cs) + 1
  | _ => 0
def depthOfEach : List Instr → Nat
  | [] => 0
  | i :: is => max (depthOf i) (depthOfEach is)
def depthOfClauses : List Clause → Nat
  | [] => 0
  | .CATCH _ is :: cs => max (depthOfEach is) (depthOfClauses cs)
  | .CATCH_ALL is :: cs => max (depthOfEach is) (depthOfClauses cs)
end

/-- The labels that an instruction can branch to. -/
def targets : Instr → List LabelIdx
  | .BR l | .BR_IF l | .BR_ON_NULL l | .BR_ON_NON_NULL l | .BR_ON_CAST l _ _ | .BR_ON_CAST_FAIL l _ _ => [l]
  | .BR_TABLE ls l => ls ++ [l]
  | .TRY_TABLE _ cs _ => cs.map fun | .CATCH _ l | .CATCH_REF _ l | .CATCH_ALL l | .CATCH_ALL_REF l => l
  | _ => []

mutual
/-- How many instructions are between each branch and its target. Each instruction has a number, by its place in the text, and `at_` is the one of this; `labels` has
for each block around it the number of the instruction with which the program goes on after a branch: the first of a loop, and the one behind any other. -/
def distancesOf (at_ : Nat) (labels : List Nat) : Instr → List Nat
  | .BLOCK _ is => distancesOfEach (at_ + 1) ((at_ + 1 + (instrsOfEach is).length) :: labels) is
  | .LOOP _ is => distancesOfEach (at_ + 1) ((at_ + 1) :: labels) is
  | .IF_ELSE _ is js =>
    let behind := at_ + 1 + (instrsOfEach is).length + (instrsOfEach js).length
    distancesOfEach (at_ + 1) (behind :: labels) is ++ distancesOfEach (at_ + 1 + (instrsOfEach is).length) (behind :: labels) js
  | .TRY_TABLE bt cs is => distances at_ labels (.TRY_TABLE bt cs []) ++ distancesOfEach (at_ + 1) ((at_ + 1 + (instrsOfEach is).length) :: labels) is
  | .TRY _ is cs =>
    let behind := at_ + 1 + (instrsOfEach is).length + (instrsOfClauses cs).length
    distancesOfEach (at_ + 1) (behind :: labels) is ++ distancesOfClauses (at_ + 1 + (instrsOfEach is).length) (behind :: labels) cs
  | .TRY_DELEGATE _ is _ => distancesOfEach (at_ + 1) ((at_ + 1 + (instrsOfEach is).length) :: labels) is
  | i => distances at_ labels i
def distancesOfEach (at_ : Nat) (labels : List Nat) : List Instr → List Nat
  | [] => []
  | i :: is => distancesOf at_ labels i ++ distancesOfEach (at_ + (instrsOf i).length) labels is
def distancesOfClauses (at_ : Nat) (labels : List Nat) : List Clause → List Nat
  | [] => []
  | .CATCH _ is :: cs => distancesOfEach at_ labels is ++ distancesOfClauses (at_ + (instrsOfEach is).length) labels cs
  | .CATCH_ALL is :: cs => distancesOfEach at_ labels is ++ distancesOfClauses (at_ + (instrsOfEach is).length) labels cs
/-- Those of one instruction, without what is in it. -/
def distances (at_ : Nat) (labels : List Nat) (i : Instr) : List Nat :=
  (targets i).filterMap fun l => labels[l.toNat]?.map fun to => if at_ < to then to - at_ - 1 else at_ - to
end

/-- The sub types of a module by their index. -/
def subtypes (m : Module) : List SubType := m.types.flatMap fun t => match t.rectype with | .REC sts => sts

/-- How far each type is from one without a supertype. A supertype has a smaller index. -/
def subtypingDepths (sts : List SubType) : List Nat :=
  sts.foldl (init := []) fun depths st => depths ++ [match st with
    | .SUB _ supers _ => most (supers.map fun | .IDX x => (depths[x.toNat]?.getD 0) + 1 | _ => 1)]

def importsOf (m : Module) (is : ExternType → Bool) : Nat := (m.imports.filter fun i => is i.externtype).length

/-- The expressions of a module that have to be constant. -/
def constants (m : Module) : List Expr :=
  m.globals.map (·.expr) ++ m.tables.map (·.expr) ++ m.elems.flatMap (fun e => e.exprs ++ match e.elemmode with | .ACTIVE _ offset => [offset] | _ => []) ++
    m.datas.flatMap fun d => match d.datamode with | .ACTIVE _ offset => [offset] | _ => []

def namesOf (m : Module) : List Name := m.imports.flatMap (fun i => [i.name, i.name_2]) ++ m.exports.map (·.name)

/-- How many parameters and results the type of a block has. -/
def blockArity (sts : List SubType) : BlockType → Nat × Nat
  | .RESULT t? => (0, t?.toList.length)
  | .IDX x => match sts[x.toNat]? with
    | some (.SUB _ _ (.FUNC ts us)) => (ts.length, us.length)
    | _ => (0, 0)

/-- How much of a dimension a module has. -/
def Structure.of (m : Module) : Structure → Nat
  | .types => (subtypes m).length
  | .functions => importsOf m (fun | .FUNC _ => true | _ => false) + m.funcs.length
  | .tables => importsOf m (fun | .TABLE _ => true | _ => false) + m.tables.length
  | .memories => importsOf m (fun | .MEM _ => true | _ => false) + m.mems.length
  | .globals => importsOf m (fun | .GLOBAL _ => true | _ => false) + m.globals.length
  | .tags => importsOf m (fun | .TAG _ => true | _ => false) + m.tags.length
  | .elementSegments => m.elems.length
  | .dataSegments => m.datas.length
  | .imports => m.imports.length
  | .exports => m.exports.length
  | .subtypesOfGroup => most (m.types.map fun t => match t.rectype with | .REC sts => sts.length)
  | .subtypingDepth => most (subtypingDepths (subtypes m))
  | .fields => most ((subtypes m).map fun | .SUB _ _ (.STRUCT fs) => fs.length | _ => 0)
  | .parameters => most ((subtypes m).map fun | .SUB _ _ (.FUNC ts _) => ts.length | _ => 0)
  | .results => most ((subtypes m).map fun | .SUB _ _ (.FUNC _ us) => us.length | _ => 0)
  | .blockParameters => most (bodies.flatMap fun is => (is.filterMap blockType?).map fun bt => (blockArity (subtypes m) bt).1)
  | .blockResults => most (bodies.flatMap fun is => (is.filterMap blockType?).map fun bt => (blockArity (subtypes m) bt).2)
  | .locals => most (m.funcs.map fun f => f.locals.length)
  | .instructions => most (bodies.map List.length)
  | .instructionsOfBlock => most (bodies.flatMap fun is => (is.filter fun i => (blockType? i).isSome).map fun i => (instrsOf i).length - 1)
  | .blocks => most (bodies.map fun is => (is.filterMap blockType?).length)
  | .blockDepth => most (m.funcs.map fun f => depthOfEach f.expr)
  | .tableLabels => most (bodies.flatMap fun is => is.map fun | .BR_TABLE ls _ => ls.length + 1 | _ => 0)
  | .constantInstructions => most ((constants m).map fun e => (instrsOfEach e).length)
  -- A function's body is a block of its own, whose label is behind its last instruction.
  | .branchDistance => most (m.funcs.flatMap fun f => distancesOfEach 0 [(instrsOfEach f.expr).length] f.expr)
  | .branchDepth => most (bodies.flatMap fun is => is.flatMap fun i => (targets i).map BitVec.toNat)
  | .fixedArray => most ((bodies ++ (constants m).map instrsOfEach).flatMap fun is => is.map fun | .ARRAY_NEW_FIXED _ n => n.toNat | _ => 0)
  | .elementSegment => most (m.elems.map fun e => e.exprs.length)
  | .dataSegment => most (m.datas.map fun d => d.bytes.length)
  | .name => most ((namesOf m).map fun nm => (Spec.utf8 nm).length)
  | .characters => most ((namesOf m).flatMap fun nm => nm.map Char.toNat)
where
  /-- All instructions of each function. -/
  bodies : List (List Instr) := m.funcs.map fun f => instrsOfEach f.expr

/-! ## The bytes of a module -/

/-- "For a module given in binary format, additional limitations may be imposed on the following dimensions" (Binary Format), all in bytes but the last. -/
inductive Binary where
  /-- "the size of a module" -/
  | module
  /-- "the size of any section" -/
  | section_
  /-- "the size of an individual function's code" -/
  | code
  /-- "the size of a structured control instruction" -/
  | block
  /-- "the size of an individual constant expression's instruction sequence" -/
  | constant
  /-- "the number of sections" -/
  | sections
deriving DecidableEq, Repr

/-- What it is, for a message. -/
def Binary.text : Binary → String
  | .module => "the size of the module"
  | .section_ => "the size of a section"
  | .code => "the size of a function's code"
  | .block => "the size of a block"
  | .constant => "the size of a constant expression"
  | .sections => "the number of sections"

/-- The sections of a module: the number of each, and where its contents begin and end. -/
def sectionsOf (a : ByteArray) : (fuel : Nat) → (at_ : Nat) → List (Byte × Nat × Nat)
  | 0, _ => []
  | fuel + 1, i => if h : i < a.size then match Wasm.Binary.u32 a (i + 1) with
      | .ok n j => (a[i], j, j + n.toNat) :: sectionsOf a fuel (j + n.toNat)
      | .fail _ _ => []
    else []

/-- Where the parts begin and end that have their size in front, `n` of them from `at_` on: the functions of the code section. -/
def sizedParts (a : ByteArray) : (n : Nat) → (at_ : Nat) → List (Nat × Nat)
  | 0, _ => []
  | n + 1, i => match Wasm.Binary.u32 a i with
    | .ok k j => (j, j + k.toNat) :: sizedParts a n (j + k.toNat)
    | .fail _ _ => []

/-- The functions of a module's code section. -/
def codesOf (a : ByteArray) : List (Nat × Nat) := (sectionsOf a a.size 8).flatMap fun (id, i, _) =>
  if id = 10 then match Wasm.Binary.u32 a i with | .ok n j => sizedParts a n.toNat j | .fail _ _ => [] else []

/-- Behind what a reading reads at a place. -/
def behind {α : Type} (r : Wasm.Reading α) (a : ByteArray) (i : Nat) : Option Nat := match r.read a i with
  | .ok _ j => some j
  | .fail _ _ => none

/-- Behind `n` of them. -/
def behindEach {α : Type} (r : Wasm.Reading α) (a : ByteArray) : (n : Nat) → Nat → Option Nat
  | 0, i => some i
  | n + 1, i => (behind r a i).bind (behindEach r a n)

/-- Behind a list: its length, and that many. -/
def behindList {α : Type} (r : Wasm.Reading α) (a : ByteArray) (i : Nat) : Option Nat := match Wasm.Binary.u32 a i with
  | .ok n j => behindEach r a n.toNat j
  | .fail _ _ => none

/-- The sizes of the blocks in an expression that goes from `i` to `to`: each from its opcode to its `end`. -/
def blockSizes (a : ByteArray) (to : Nat) : (fuel : Nat) → (at_ : Nat) → List Nat
  | 0, _ => []
  | fuel + 1, i => if h : i < min to a.size then
      let b := a[i]
      if b = 0x05 ∨ b = 0x0B ∨ b = 0x19 then blockSizes a to fuel (i + 1)
      -- The clauses of a legacy `try`, and its `delegate`, have an index behind the byte.
      else if b = 0x07 ∨ b = 0x18 then blockSizes a to fuel ((behind Wasm.Binary.Bu32 a (i + 1)).getD to)
      else match Wasm.Binary.instr a.size a i with
        | .fail _ _ => []
        | .ok _ j => if b = 0x02 ∨ b = 0x03 ∨ b = 0x04 ∨ b = 0x06 ∨ b = 0x1F then
            let head := (behind Wasm.Binary.Bblocktype a (i + 1)).bind fun k => if b = 0x1F then behindList Wasm.Binary.Bcatch a k else some k
            (j - i) :: blockSizes a to fuel (head.getD to)
          else blockSizes a to fuel j
    else []

/-- The places of the constant expressions in the contents of a section: of its tables, globals, element segments or data segments. For each kind of these the parts that stand in front of one are passed over. -/
def constantsAt (a : ByteArray) (id : Byte) : (n : Nat) → (at_ : Nat) → List (Nat × Nat)
  | 0, _ => []
  | n + 1, i =>
    let expr (i : Nat) : Option (List (Nat × Nat) × Nat) := (behind Wasm.Binary.Bexpr a i).map fun j => ([(i, j)], j)
    let exprs (i : Nat) : Option (List (Nat × Nat) × Nat) := match Wasm.Binary.u32 a i with
      | .ok k j => (List.range k.toNat).foldlM (fun (all, j) _ => (expr j).map fun (one, j) => (all ++ one, j)) ([], j)
      | .fail _ _ => none
    let u32 := behind Wasm.Binary.Bu32 a
    let reftype := behind Wasm.Binary.Breftype a
    let functions := behindList Wasm.Binary.Bfuncidx a
    let bytes (i : Nat) : Option Nat := match Wasm.Binary.u32 a i with | .ok k j => some (j + k.toNat) | .fail _ _ => none
    let one : Option (List (Nat × Nat) × Nat) := do
      if id = 0x04 then
        if a[i]? = some 0x40 then expr (← behind Wasm.Binary.Btabletype a (i + 2)) else return ([], ← behind Wasm.Binary.Btabletype a i)
      else if id = 0x06 then expr (← behind Wasm.Binary.Bglobaltype a i)
      else match Wasm.Binary.u32 a i with
        | .fail _ _ => none
        | .ok kind j =>
          let kind := kind.toNat
          if id = 0x0B then
            if kind = 1 then return ([], ← bytes j)
            else let (es, j) ← expr (← if kind = 2 then u32 j else some j); return (es, ← bytes j)
          else
            -- Kinds 2 and 6 have a table index; even ones have an offset; 0 and 4 have no type, those up to 3 have functions, and the others expressions.
            let (offset, j) ← if kind % 2 = 0 then expr (← if kind = 2 ∨ kind = 6 then u32 j else some j) else some ([], j)
            let j ← if kind = 0 ∨ kind = 4 then some j else if kind < 4 then some (j + 1) else reftype j
            if kind < 4 then return (offset, ← functions j) else let (es, j) ← exprs j; return (offset ++ es, j)
    match one with
    | some (es, j) => es ++ constantsAt a id n j
    | none => []

/-- How much of a dimension the bytes of a module have. -/
def Binary.of (a : ByteArray) : Binary → Nat
  | .module => a.size
  | .section_ => most ((sectionsOf a a.size 8).map fun (_, i, j) => j - i)
  | .code => most ((codesOf a).map fun (i, j) => j - i)
  | .block => most ((codesOf a).flatMap fun (i, j) => match behindList Wasm.Binary.Bgroup a i with | some k => blockSizes a j a.size k | none => [])
  | .constant => most ((sectionsOf a a.size 8).flatMap fun (id, i, _) => if id = 0x04 ∨ id = 0x06 ∨ id = 0x09 ∨ id = 0x0B then
      match Wasm.Binary.u32 a i with | .ok n j => (constantsAt a id n.toNat j).map fun (i, j) => j - i | .fail _ _ => [] else [])
  | .sections => (sectionsOf a a.size 8).length

/-! ## The source text of a module -/

/-- "For a module given in text format, additional limitations may be imposed on the following dimensions" (Text Format). -/
inductive Text where
  /-- "the size of the source text", in characters -/
  | source
  /-- "the size of any syntactic element", in tokens: what is between a bracket and the one that closes it. -/
  | element
  /-- "the size of an individual token" -/
  | token
  /-- "the nesting depth of folded instructions" -/
  | folded
  /-- "the length of symbolic identifiers" -/
  | identifiers
  /-- "the range of literal characters allowed in the source text": the largest code point. -/
  | characters
deriving DecidableEq, Repr

/-- What it is, for a message. -/
def Text.text : Text → String
  | .source => "the size of the text"
  | .element => "the number of tokens between two brackets"
  | .token => "the length of a token"
  | .folded => "the number of folded instructions in one another"
  | .identifiers => "the length of an identifier"
  | .characters => "the code point of a character"

/-- What stands behind an opening bracket that is not a folded instruction. -/
def headsOfOthers : List String :=
  ["module", "rec", "type", "sub", "struct", "array", "func", "field", "mut", "param", "result", "ref", "import", "export", "tag", "global", "memory", "table", "local", "data", "elem",
    "start", "offset", "item", "then", "else", "do", "delegate", "catch", "catch_ref", "catch_all", "catch_all_ref"]

/-- The sizes of the bracketed parts of a text, and how deep each folded instruction is in others. `open_` has for each bracket that is open the number of tokens since, and whether it is one of an
instruction. -/
def elementsOf : (open_ : List (Nat × Bool)) → List String → List Nat × List Nat
  | _, [] => ([], [])
  | open_, "(" :: ts =>
    let folded := match ts with | t :: _ => !headsOfOthers.contains t | [] => false
    let (sizes, depths) := elementsOf ((1, folded) :: open_.map fun (n, f) => (n + 1, f)) ts
    (sizes, (if folded then (open_.filter (·.2)).length + 1 else 0) :: depths)
  | (n, _) :: open_, ")" :: ts =>
    let (sizes, depths) := elementsOf (open_.map fun (n, f) => (n + 1, f)) ts
    ((n + 1) :: sizes, depths)
  | open_, _ :: ts => elementsOf (open_.map fun (n, f) => (n + 1, f)) ts

/-- How much of a dimension a text has, which has these tokens. -/
def Text.of (source : List Char) (tokens : List String) : Text → Nat
  | .source => source.length
  | .element => most (elementsOf [] tokens).1
  | .token => most (tokens.map String.length)
  | .folded => most (elementsOf [] tokens).2
  | .identifiers => most (tokens.map fun t => if t.startsWith "$" then t.length - 1 else 0)
  | .characters => most (source.map Char.toNat)

/-! ## What is allowed -/

/-- The most that an implementation allows of each dimension, and nothing where it has no limit. "Concrete limits are usually not fixed", so these are of one implementation at one time. -/
structure Allowed where
  structure_ : Structure → Option Nat := fun _ => none
  binary : Binary → Option Nat := fun _ => none
  text : Text → Option Nat := fun _ => none
  execution : Execution → Option Nat := fun _ => none

/-- "If the runtime limits of an implementation are exceeded during execution of a computation, then it may terminate that computation and report an implementation-specific error to the
invoking code": a program can end so at a configuration where one is exceeded. -/
def MayEnd (allowed : Allowed) (modules : Nat) (c : Config) (d : Execution) : Prop := Exceeded allowed.execution (Execution.of modules c) d

/-- A function of the same type that traps whenever it is called. -/
def trapping (f : Func) : Func := .FUNC f.typeidx [] [.UNREACHABLE]

/-- "An implementation may defer validation of individual functions until they are first invoked. If a function turns out to be invalid, then the invocation, and every consecutive call to
the same function, results in a trap." So it can run `m'` for a module `m`: a valid one that only has other functions, and where a function is another, it traps, and the one of `m` is not valid in its place. -/
structure Deferred (m m' : Module) : Prop where
  valid : ∃ mt, Spec.Module_ok m' mt
  rest : m' = { m with funcs := m'.funcs }
  length : m'.funcs.length = m.funcs.length
  each : ∀ (i : Nat) (f f' : Func), m.funcs[i]? = some f → m'.funcs[i]? = some f' → f' = f ∨ (f' = trapping f ∧ ¬∃ mt, Spec.Module_ok { m with funcs := m'.funcs.set i f } mt)

end Limit

end Wasm
