import Wasm.Text.Inserted
import Wasm.Text.Instructions

/-!
# The modules of a text

A module can use what it declares later, so it is read in four steps: the first one collects the names of each kind from all declarations; the second one reads the types; the third one inserts a type at the end for each type use
without an index that needs one; and the fourth one reads everything else in its order, where every type is there (spec 016 FR2).
-/

namespace Wasm.Text

/-! ## Declarations with their names -/

/-- What stands in front of a declaration's own part: its name, the names under which it is exported, and from where it is imported. -/
structure Front where
  name : Option Name
  exports : List Name
  import_ : Option (Name × Name)

/-- `Texportdots* Timportdots?` behind the name. -/
def front (nodes : List Node) : P (Front × List Node) := do
  let (name, rest) := id? nodes
  let (exports, rest) ← exportsOf rest.length [] rest
  match group? "import" rest with
  | some (inside, rest) => do
    let (nm_1, more) ← Text.name inside
    let (nm_2, more) ← Text.name more
    done more
    pure (⟨name, exports, some (nm_1, nm_2)⟩, rest)
  | none => pure (⟨name, exports, none⟩, rest)
where
  exportsOf : Nat → List Name → List Node → P (List Name × List Node)
    | 0, acc, nodes => pure (acc.reverse, nodes)
    | n + 1, acc, nodes => match group? "export" nodes with
      | some (inside, rest) => do let (nm, more) ← Text.name inside; done more; exportsOf n (nm :: acc) rest
      | none => pure (acc.reverse, nodes)

/-- A declaration: its keyword and what follows it in the brackets. -/
structure Declaration where
  source : List Char
  word : String
  nodes : List Node

def declaration : Node → P Declaration
  | .list source (.atom ⟨word, .word, _⟩ :: nodes) => pure ⟨source, word, nodes⟩
  | node => unexpected [node]

/-- An import of several things from one module, written out as the grammar says: an import for each of its items. One without items brings nothing, and is kept only so that somebody reads the
name and the type in it. -/
def writtenOut (d : Declaration) : P (List Declaration) :=
  if d.word ≠ "import" ∨ ¬isCompact d.nodes then pure [d] else match d.nodes with
  | [] => pure [d]
  | module_ :: rest =>
    let (items, behind) := itemsOf rest
    match behind with
    | [] => pure (if items.isEmpty then [d] else items.map fun inside => { d with nodes := module_ :: inside })
    | [type] => do
      if let .list _ (_ :: inside) := type then if (id? inside).1.isSome then fail .sharedId ((inside.head?.map Node.source).getD [])
      if items.isEmpty then pure [d] else items.mapM fun
        | [name] => pure { d with nodes := [module_, name, type] }
        | inside => unexpected (inside.drop 1)
    | nodes => unexpected (nodes.drop 1)
where
  itemsOf : List Node → List (List Node) × List Node
    | .list source (.atom t :: inside) :: rest => if t.text = "item" then let (items, behind) := itemsOf rest; (inside :: items, behind) else ([], .list source (.atom t :: inside) :: rest)
    | nodes => ([], nodes)
  /-- The second name is missing. -/
  isCompact : List Node → Bool
    | _ :: .atom _ :: _ => false
    | _ => true

/-- What stands in `(type …)`. -/
def typeNode : Node → Option (List Node)
  | .list _ (.atom ⟨"type", .word, _⟩ :: nodes) => some nodes
  | _ => none

/-- The definitions of types in a declaration, `(type …)` or `(rec …)`. -/
def typedefs (d : Declaration) : List (List Node) :=
  match d.word with
  | "type" => [d.nodes]
  | "rec" => d.nodes.filterMap typeNode
  | _ => []

/-- The names that a declaration adds. A table or a memory with its contents adds a segment, too. -/
def Scope.add (s : Scope) (d : Declaration) : Scope :=
  let (name, rest) := id? d.nodes
  let ofKind (s : Scope) (word : String) (name : Option Name) : Scope := match word with
    | "tag" => { s with tags := name :: s.tags }
    | "global" => { s with globals := name :: s.globals }
    | "memory" => { s with mems := name :: s.mems }
    | "table" => { s with tables := name :: s.tables }
    | "func" => { s with funcs := name :: s.funcs }
    | _ => s
  match d.word with
  | "type" | "rec" => (typedefs d).foldl (init := s) fun s nodes =>
    let (name, _) := id? nodes
    { s with types := name :: s.types }
  | "import" => match d.nodes with
    | [_, _, .list _ (.atom ⟨word, .word, _⟩ :: inside)] => ofKind s word (id? inside).1
    | _ => s
  | "data" => { s with datas := name :: s.datas }
  | "elem" => { s with elems := name :: s.elems }
  | word =>
    let s := ofKind s word name
    if word = "memory" ∧ (rest.any fun n => (group? "data" [n]).isSome) then { s with datas := none :: s.datas }
    else if word = "table" ∧ (rest.any fun n => (group? "elem" [n]).isSome) ∧ ¬(rest.any fun n => (group? "import" [n]).isSome) then { s with elems := none :: s.elems }
    else s

/-- All names, in the order of the declarations. No name may be there twice in one kind. -/
def scopeOf (ds : List Declaration) : P Scope := do
  let s := ds.foldl Scope.add ({} : Scope)
  let s : Scope := ⟨s.types.reverse, s.tags.reverse, s.globals.reverse, s.mems.reverse, s.tables.reverse, s.funcs.reverse, s.datas.reverse, s.elems.reverse, [], #[]⟩
  let source := (ds.getLast?.map (·.source)).getD []
  unique "type" s.types source
  unique "tag" s.tags source
  unique "global" s.globals source
  unique "memory" s.mems source
  unique "table" s.tables source
  unique "function" s.funcs source
  unique "data segment" s.datas source
  unique "element segment" s.elems source
  pure s

/-- The recursive type of a declaration of types, with the names of the fields of each of its definitions. -/
def recursive (s : Scope) (d : Declaration) : P (RecType × List (List (Option Name))) := do
  if d.word = "rec" ∧ (typedefs d).length ≠ d.nodes.length then unexpected (d.nodes.filter fun n => (typeNode n).isNone)
  let sts ← (typedefs d).mapM fun nodes => subtype s (id? nodes).2
  few sts [.list d.source []]
  pure (.REC (sts.map (·.1)), sts.map (·.2))

/-- The definitions of a recursive type. -/
def definitions : RecType → List (Option DefType)
  | .REC sts => (List.range sts.length).map fun i => some (.DEF (.REC sts) i)

/-- The type use in front of these nodes, if it has no index. -/
def useOf (nodes : List Node) : List Use := if (group? "type" nodes).isSome then [] else [(false, nodes)]

/-- What stands behind the inline exports and the inline import of a function or a tag. -/
def behindDots : List Node → List Node
  | [] => []
  | n :: ns => if (group? "export" [n]).isSome ∨ (group? "import" [n]).isSome then behindDots ns else n :: ns

/-- The type uses without an index of a declaration, in the order in which they appear once all abbreviations are expanded. -/
def usesOf (d : Declaration) : List Use :=
  match d.word with
  | "type" | "rec" | "export" | "start" => []
  | "import" => match d.nodes.getLast? with
    | some (.list _ (.atom t :: inside)) => if t.text = "func" ∨ t.text = "tag" then useOf (behindId inside) else []
    | _ => []
  | "func" | "tag" =>
    let rest := behindDots (behindId d.nodes)
    (usesAll (useOf rest) rest).reverse
  | _ => (usesAll [] d.nodes).reverse

/-! ## The other declarations -/

/-- What is read of a module, each part with the last one first. -/
structure Parts where
  imports : List Import := []
  tags : List Tag := []
  globals : List Global := []
  mems : List Mem := []
  tables : List Table := []
  funcs : List Func := []
  datas : List Data := []
  elems : List Elem := []
  start : Option Start := none
  exports : List Export := []
  /-- How many of each kind there are so far, imported ones included. -/
  nTags : Nat := 0
  nGlobals : Nat := 0
  nMems : Nat := 0
  nTables : Nat := 0
  nFuncs : Nat := 0

/-- What comes first among these that no import may follow. -/
def Parts.blocks (p : Parts) : Option String :=
  if !p.funcs.isEmpty then some "function" else if !p.tables.isEmpty then some "table" else if !p.mems.isEmpty then some "memory" else if !p.globals.isEmpty then some "global" else if !p.tags.isEmpty then some "tag" else none

def Parts.importing (p : Parts) (nm_1 nm_2 : Name) (xt : ExternType) (source : List Char) : P Parts :=
  match p.blocks with
  | some what => fail (.importAfter what) source
  | none =>
    let p := { p with imports := .IMPORT nm_1 nm_2 xt :: p.imports }
    pure (match xt with
      | .TAG _ => { p with nTags := p.nTags + 1 }
      | .GLOBAL _ => { p with nGlobals := p.nGlobals + 1 }
      | .MEM _ => { p with nMems := p.nMems + 1 }
      | .TABLE _ => { p with nTables := p.nTables + 1 }
      | .FUNC _ => { p with nFuncs := p.nFuncs + 1 })

def Parts.exporting (p : Parts) (names : List Name) (what : Idx → ExternIdx) (i : Nat) : Parts :=
  { p with exports := (names.map fun nm => .EXPORT nm (what (BitVec.ofNat 32 i))).reverse ++ p.exports }

/-- `Texterntype_` without the name, by its keyword. -/
def externtype (s : Scope) (word : String) (nodes : List Node) : P (ExternType × List Node) := do
  match word with
  | "tag" => do let (x, _, rest) ← typeuse s nodes; pure (.TAG (.IDX x), rest)
  | "global" => do let (gt, rest) ← globaltype s nodes; pure (.GLOBAL gt, rest)
  | "memory" => do let (mt, rest) ← memtype nodes; pure (.MEM mt, rest)
  | "table" => do let (tt, rest) ← tabletype s nodes; pure (.TABLE tt, rest)
  | "func" => do let (x, _, rest) ← typeuse s nodes; pure (.FUNC (.IDX x), rest)
  | _ => unexpected nodes

/-- `Tdatastring`: strings one behind the other. -/
def strings : List Node → P (List Byte)
  | [] => pure []
  | .atom ⟨_, .string bytes, _⟩ :: rest => do pure (bytes ++ (← strings rest))
  | nodes => unexpected nodes

/-- `Toffsetexpr_` -/
def offset (I : Around) (nodes : List Node) : P (Expr × List Node) :=
  match group? "offset" nodes with
  | some (inside, rest) => do let e ← expr I inside; pure (e, rest)
  | none => oneFolded I nodes

/-- The expressions of elements: `(item …)` or one folded instruction each. -/
def elements (I : Around) (nodes : List Node) : P (List Expr) := allOf (fun nodes => match group? "item" nodes with
  | some (inside, rest) => do let e ← expr I inside; pure (e, rest)
  | none => oneFolded I nodes) nodes.length [] nodes

/-- Functions as elements. -/
def functions (I : Around) (nodes : List Node) : P (RefType × List Expr) := do
  let xs ← allOf (I.index .funcidx) nodes.length [] nodes
  pure (.REF none .FUNC, xs.map fun x => [.REF_FUNC x])

/-- `Telemlist_` -/
def elemlist (I : Around) (nodes : List Node) : P (RefType × List Expr) := do
  match nodes with
  | .atom ⟨"func", .word, _⟩ :: rest => functions I rest
  | nodes => do let (rt, rest) ← reftype I.scope nodes; pure (rt, ← elements I rest)

/-- The number 0 as an address. -/
def zero : AddrType → Expr
  | .I32 => [.CONST .I32 (0 : uN 32)]
  | .I64 => [.CONST .I64 (0 : uN 64)]

/-- The locals of a function. -/
def locals (s : Scope) (nodes : List Node) : P (List (ValType × Option Name) × List Node) := groups "local" (valtype s) nodes.length [] nodes

/-- A declaration that is not one of types. -/
def Parts.add (s : Scope) (p : Parts) (d : Declaration) : P Parts := do
  let I : Around := ⟨s, [], []⟩
  match d.word with
  | "type" | "rec" => pure p
  | "import" => do
    let (nm_1, rest) ← name d.nodes
    match rest with
    | [] => pure p
    | [.list _ (.atom ⟨word, .word, _⟩ :: inside)] => do
      let (_, more) ← externtype s word (id? inside).2
      done more
      pure p
    | rest => do
      let (nm_2, rest) ← name rest
      match rest with
      | [.list _ (.atom ⟨word, .word, _⟩ :: inside)] => do
        let (xt, more) ← externtype s word (id? inside).2
        done more
        p.importing nm_1 nm_2 xt d.source
      | nodes => unexpected nodes
  | "export" => do
    let (nm, rest) ← name d.nodes
    match rest with
    | [.list _ (.atom ⟨word, .word, _⟩ :: inside)] => do
      let one (sp : Space) (what : Idx → ExternIdx) : P Parts := do
        let (x, more) ← I.index sp inside
        done more
        pure { p with exports := .EXPORT nm (what x) :: p.exports }
      match word with
      | "tag" => one .tagidx .TAG
      | "global" => one .globalidx .GLOBAL
      | "memory" => one .memidx .MEM
      | "table" => one .tableidx .TABLE
      | "func" => one .funcidx .FUNC
      | _ => unexpected rest
    | nodes => unexpected nodes
  | "start" => do
    let (x, rest) ← I.index .funcidx d.nodes
    done rest
    if p.start.isSome then fail .starts d.source else pure { p with start := some (.START x) }
  | "data" => do
    let (_, rest) := id? d.nodes
    match rest with
    | [] | .atom _ :: _ => do let bytes ← strings rest; pure { p with datas := .DATA bytes .PASSIVE :: p.datas }
    | _ => do
      let (x, rest) ← match group? "memory" rest with
        | some (inside, rest) => do let (x, more) ← I.index .memidx inside; done more; pure (x, rest)
        | none => pure (0, rest)
      let (e, rest) ← offset I rest
      let bytes ← strings rest
      pure { p with datas := .DATA bytes (.ACTIVE x e) :: p.datas }
  | "elem" => do
    let (_, rest) := id? d.nodes
    let isList : Bool := (rest.head?.map fun | .atom _ => true | .list _ (.atom ⟨"ref", .word, _⟩ :: _) => true | _ => false).getD true
    match rest with
    | .atom ⟨"declare", .word, _⟩ :: rest => do let (rt, es) ← elemlist I rest; pure { p with elems := .ELEM rt es .DECLARE :: p.elems }
    | rest =>
      if isList then do let (rt, es) ← elemlist I rest; pure { p with elems := .ELEM rt es .PASSIVE :: p.elems }
      else do
        let short := (group? "table" rest).isNone
        let (x, rest) ← match group? "table" rest with
          | some (inside, rest) => do let (x, more) ← I.index .tableidx inside; done more; pure (x, rest)
          | none => pure (0, rest)
        let (e, rest) ← offset I rest
        -- Functions can stand there by themselves only where no table does.
        let (rt, es) ← if short ∧ (rest.isEmpty ∨ isIndex rest) then functions I rest else elemlist I rest
        pure { p with elems := .ELEM rt es (.ACTIVE x e) :: p.elems }
  | word =>
    if word ≠ "tag" ∧ word ≠ "global" ∧ word ≠ "memory" ∧ word ≠ "table" ∧ word ≠ "func" then unexpected [.atom ⟨word, .word, d.source⟩]
    let (f, rest) ← front d.nodes
    let p := match word with
      | "tag" => p.exporting f.exports .TAG p.nTags
      | "global" => p.exporting f.exports .GLOBAL p.nGlobals
      | "memory" => p.exporting f.exports .MEM p.nMems
      | "table" => p.exporting f.exports .TABLE p.nTables
      | _ => p.exporting f.exports .FUNC p.nFuncs
    match f.import_ with
    | some (nm_1, nm_2) => do let (xt, more) ← externtype s word rest; done more; p.importing nm_1 nm_2 xt d.source
    | none => match word with
      | "tag" => do let (x, _, more) ← typeuse s rest; done more; pure { p with tags := .TAG (.IDX x) :: p.tags, nTags := p.nTags + 1 }
      | "global" => do let (gt, more) ← globaltype s rest; let e ← expr I more; pure { p with globals := .GLOBAL gt e :: p.globals, nGlobals := p.nGlobals + 1 }
      | "memory" => do
        let (at_, more) := addrtype rest
        match more with
        | [.list _ (.atom ⟨"data", .word, _⟩ :: inside)] => do
          let bytes ← strings inside
          let pages : U64 := BitVec.ofNat 64 ((bytes.length + 65535) / 65536)
          let x : Idx := BitVec.ofNat 32 p.nMems
          pure { p with mems := .MEMORY (.PAGE at_ ⟨pages, some pages⟩ none) :: p.mems, nMems := p.nMems + 1, datas := .DATA bytes (.ACTIVE x (zero at_)) :: p.datas }
        | _ => do let (mt, more) ← memtype rest; done more; pure { p with mems := .MEMORY mt :: p.mems, nMems := p.nMems + 1 }
      | "table" => do
        let (at_, more) := addrtype rest
        match ← reftype? s more with
        | some (rt, [.list _ (.atom ⟨"elem", .word, _⟩ :: inside)]) => do
          let es ← if inside.isEmpty ∨ isIndex inside then do let (_, es) ← functions I inside; pure es else elements I inside
          let n : U64 := BitVec.ofNat 64 es.length
          let x : Idx := BitVec.ofNat 32 p.nTables
          pure { p with tables := .TABLE (.mk at_ ⟨n, some n⟩ rt) [.REF_NULL rt.heaptype] :: p.tables, nTables := p.nTables + 1, elems := .ELEM rt es (.ACTIVE x (zero at_)) :: p.elems }
        | some (_, more) => unexpected more
        | none => do
          let (tt, more) ← tabletype s rest
          let e ← if more.isEmpty then pure [.REF_NULL tt.reftype.heaptype] else expr I more
          pure { p with tables := .TABLE tt e :: p.tables, nTables := p.nTables + 1 }
      | _ => do
        let (x, params, more) ← typeuse s rest
        let (ls, body) ← locals s more
        countable s x (ls.map (·.2)) d.source
        let names := params ++ ls.map (·.2)
        unique "local" names d.source
        let e ← expr ⟨s, names, []⟩ body
        pure { p with funcs := .FUNC x (ls.map fun l => .LOCAL l.1) e :: p.funcs, nFuncs := p.nFuncs + 1 }

/-- The module with these declarations. -/
def moduleOf (nodes : List Node) : P Module := do
  let ds := (← (← nodes.mapM declaration).mapM writtenOut).flatten
  let s ← scopeOf ds
  let types ← (ds.filter fun d => d.word = "type" ∨ d.word = "rec").mapM (recursive s)
  let fields := (types.map (·.2)).flatten
  fields.forM fun names => unique "field" names ((ds.getLast?.map (·.source)).getD [])
  let written := (types.flatMap fun t => definitions t.1).toArray
  let defs := insertTypes s written (ds.flatMap usesOf)
  let s := { s with fields, defs }
  let p ← ds.foldlM (Parts.add s) ({} : Parts)
  let added := (defs.toList.drop written.size).filterMap fun
    | some (.DEF rt _) => some rt
    | none => none
  pure (.MODULE ((types.map (·.1) ++ added).map .TYPE) p.imports.reverse p.tags.reverse p.globals.reverse p.mems.reverse p.tables.reverse p.funcs.reverse p.datas.reverse p.elems.reverse p.start p.exports.reverse)

/-- Of two mistakes the one that comes first in the text. What is wrong with names shows only once all of it is read, so a word that no grammar has comes before that. -/
def firstMistake {α : Type} (nodes : List Node) (answer : Except Fault α) : Except Fault α :=
  match reservedIn? nodes with
  | none => answer
  | some t =>
    let reserved : Except Fault α := .error ⟨unknownWord t.text, t.source⟩
    match answer with
    | .error ⟨.unexpectedToken _, source⟩ => if source.length > t.source.length then answer else reserved
    | _ => reserved

/-- `Tmodule` in the language with all proposals: the name that the text gives it, and the module. "In a source file, the toplevel `(module …)` surrounding the module body may be omitted." -/
def moduleOfAll (nodes : List Node) : Except Fault (Option Name × Module) :=
  match nodes with
  | [.list _ (.atom ⟨"module", .word, _⟩ :: inside)] =>
    let (name, rest) := id? inside
    firstMistake rest (do pure (name, ← moduleOf rest))
  | nodes => firstMistake nodes (do pure (none, ← moduleOf nodes))

/-! ## With some proposals on -/

/-- The first import of several things at once, from its bracket on. -/
def compactIn? (nodes : List Node) : Option (List Char) :=
  let decls := match nodes with
    | [.list _ (.atom ⟨"module", .word, _⟩ :: inside)] => inside
    | nodes => nodes
  decls.findSome? fun
    | .list source (.atom ⟨"import", .word, _⟩ :: inside) => if writtenOut.isCompact inside then some source else none
    | _ => none

/-- The proposal that a word is of. -/
def ofProposal? (word : String) : Option Proposal :=
  if word == "shared" || word == "atomic.fence" || word.startsWith "memory.atomic." || word.startsWith "i32.atomic." || word.startsWith "i64.atomic." then some .threads
  else if word == "try" || word == "do" || word == "delegate" || word == "rethrow" then some .legacyExceptions
  else if word == "i64.add128" || word == "i64.sub128" || word == "i64.mul_wide_s" || word == "i64.mul_wide_u" then some .wideArithmetic
  else none

mutual
/-- The first word of a proposal. -/
def Node.wordOf? (p : Proposal) : Node → Option (List Char)
  | .atom t => if t.kind matches .word ∧ ofProposal? t.text = some p then some t.source else none
  | .list _ nodes => wordOfAny? p nodes
def wordOfAny? (p : Proposal) : List Node → Option (List Char)
  | [] => none
  | n :: ns => (n.wordOf? p).or (wordOfAny? p ns)
end

/-- `Tmodule`: the name that the text gives it, and the module, where these proposals are on. Without one that is release 3.0. -/
def moduleOfNodes (nodes : List Node) (f : Features := {}) : Except Fault (Option Name × Module) := do
  let (name, m) ← moduleOfAll nodes
  match f.missing m, compactIn? nodes with
  | some p, _ => throw ⟨.needs p, (wordOfAny? p nodes).getD []⟩
  | none, some source => if f.compactImports = false then throw ⟨.needs .compactImports, source⟩ else if m.uses .legacyExceptions then throw ⟨.legacyBeside, source⟩
  | none, none => pure ()
  if m.uses .legacyExceptions then
    for p in [Proposal.threads, .wideArithmetic] do if m.uses p then throw ⟨.legacyBeside, (wordOfAny? p nodes).getD []⟩
  pure (name, m)

/-- The nodes of a text, with its annotations if somebody wants to `keep` them. -/
def nodesOf (source : List Char) (keep : Bool := false) : Except Fault (List Node) := do nodesFrom [] [] (← tokens source keep)

/-- A module in the text format, or what is wrong with it and where (spec 016 FR2, FR4, FR12). -/
def parse (source : String) (f : Features := {}) : Except Error Module :=
  let cs := source.toList
  match nodesOf cs >>= (moduleOfNodes · f) with
  | .ok (_, m) => .ok m
  | .error ⟨why, rest⟩ => .error ⟨why, cs.length - rest.length⟩

end Wasm.Text
