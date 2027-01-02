import Wasm.Gen.TextModules
import Wasm.Text.Instructions

/-!
# The declarations of a text

What each declaration of a module adds to it, in the order of the grammar: a function with an inline export adds the export and then the function, and a memory with its contents adds the memory and then the segment. With each comes the name that
the text gives it (spec 016 FR2).
-/

namespace Wasm.Text

/-- A declaration: its keyword and what follows it in the brackets. -/
structure Declaration where
  source : List Char
  word : String
  nodes : List Node

def declaration : Node → P Declaration
  | .list source (.atom t :: nodes) => pure ⟨source, t.text, nodes⟩
  | node => unexpected [node]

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

/-- The recursive type of a declaration of types, with the names of the fields of each of its definitions. -/
def recursive (s : Scope) (d : Declaration) : P (RecType × List (List (Option Name))) := do
  if d.word = "rec" ∧ (typedefs d).length ≠ d.nodes.length then unexpected (d.nodes.filter fun n => (typeNode n).isNone)
  let sts ← (typedefs d).mapM fun nodes => subtype s (id? nodes).2
  few sts [.list d.source []]
  pure (.REC (sts.map (·.1)), sts.map (·.2))

/-- The definitions of a recursive type. -/
def definitions : RecType → List (Option DefType)
  | .REC sts => (List.range sts.length).map fun i => some (.DEF (.REC sts) i)

/-! ## What a module has under names -/

/-- The lists of names of a module. -/
inductive Slot where
  | type | tag | global | memory | table | func | data | elem
deriving DecidableEq

/-- What can be imported and exported. -/
inductive Extern where
  | tag | global | memory | table | func
deriving DecidableEq

def externOf? (word : String) : Option Extern :=
  if word = "tag" then some .tag else if word = "global" then some .global else if word = "memory" then some .memory else if word = "table" then some .table else if word = "func" then some .func else none

def Extern.slot : Extern → Slot
  | .tag => .tag | .global => .global | .memory => .memory | .table => .table | .func => .func

def Extern.space : Extern → Space
  | .tag => .tagidx | .global => .globalidx | .memory => .memidx | .table => .tableidx | .func => .funcidx

def Extern.idx : Extern → Idx → ExternIdx
  | .tag => .TAG | .global => .GLOBAL | .memory => .MEM | .table => .TABLE | .func => .FUNC

/-- Something that a module has, with its names: one for each type, and none for an export and the start. -/
structure Entry where
  decl : Decl
  names : List (Option Name) := []
  /-- Of types the names of their fields. -/
  fields : List (List (Option Name)) := []

def externIn : ExternType → Extern
  | .TAG _ => .tag | .GLOBAL _ => .global | .MEM _ => .memory | .TABLE _ => .table | .FUNC _ => .func

/-- In which list the names of a declaration are. -/
def slotOf : Decl → Option Slot
  | .TYPE _ => some .type | .IMPORT _ _ xt => some (externIn xt).slot | .TAG _ => some .tag | .GLOBAL .. => some .global | .MEMORY _ => some .memory | .TABLE .. => some .table | .FUNC .. => some .func
  | .DATA .. => some .data | .ELEM .. => some .elem | .START _ | .EXPORT .. => none

/-- How many of each kind there are so far, imported ones included. -/
structure Counts where
  tags : Nat := 0
  globals : Nat := 0
  mems : Nat := 0
  tables : Nat := 0
  funcs : Nat := 0

def Counts.of (c : Counts) : Extern → Nat
  | .tag => c.tags | .global => c.globals | .memory => c.mems | .table => c.tables | .func => c.funcs

def Counts.add (c : Counts) (e : Entry) : Counts :=
  match slotOf e.decl with
  | some .tag => { c with tags := c.tags + e.names.length }
  | some .global => { c with globals := c.globals + e.names.length }
  | some .memory => { c with mems := c.mems + e.names.length }
  | some .table => { c with tables := c.tables + e.names.length }
  | some .func => { c with funcs := c.funcs + e.names.length }
  | _ => c

/-! ## Parts of declarations -/

/-- The index of the next one of a kind, and how long something is: numbers that the text does not have and the grammar writes, so they have to fit. -/
def numbered (N : Nat) (n : Nat) (source : List Char) : P (uN N) := if n < 2 ^ N then pure (BitVec.ofNat N n) else fail (.indexRange N) source

/-- `Texterntype_` behind its keyword and its name. -/
def externtype (s : Scope) (k : Extern) (nodes : List Node) : P ExternType :=
  match k with
  | .tag => do let (x, _, more) ← typeuse s nodes; done more; pure (.TAG (.IDX x))
  | .global => do let (gt, more) ← globaltype s nodes; done more; pure (.GLOBAL gt)
  | .memory => do let (mt, more) ← memtype nodes; done more; pure (.MEM mt)
  | .table => do let (tt, more) ← tabletype s nodes; done more; pure (.TABLE tt)
  | .func => do let (x, _, more) ← typeuse s nodes; done more; pure (.FUNC (.IDX x))

/-- `Tdatastring`: strings one behind the other. -/
def strings : List Node → P (List Byte)
  | [] => pure []
  | .atom ⟨_, .string bytes, _⟩ :: rest => do pure (bytes ++ (← strings rest))
  | nodes => unexpected nodes

/-- An index that stands in brackets behind a word, or 0: `Tmemuse_` and `Ttableuse_`. -/
def useOr0 (I : Around) (word : String) (sp : Space) (nodes : List Node) : P (Idx × List Node) :=
  match group? word nodes with
  | some (inside, rest) => do let (x, more) ← I.index sp inside; done more; pure (x, rest)
  | none => pure (0, nodes)

/-- An expression in brackets behind a word, or one folded instruction: `Toffsetexpr_` and `Telemexpr_`. -/
def exprIn (I : Around) (word : String) (nodes : List Node) : P (Expr × List Node) :=
  match group? word nodes with
  | some (inside, rest) => do let e ← expr I inside; pure (e, rest)
  | none => oneFolded I nodes

/-- The expressions of elements. -/
def elements (I : Around) (nodes : List Node) : P (List Expr) := do
  let es ← allOf (exprIn I "item") nodes.length [] nodes
  few es nodes
  pure es

/-- Functions as elements. -/
def functions (I : Around) (nodes : List Node) : P (List Expr) := do
  let xs ← allOf (I.index .funcidx) nodes.length [] nodes
  few xs nodes
  pure (xs.map fun x => [.REF_FUNC x])

/-- Whether this word stands here. -/
def isAt (word : String) : List Node → Bool
  | .atom t :: _ => t.text == word
  | _ => false

/-- The elements inside of a table: functions alone, or any. -/
def inTable (I : Around) (nodes : List Node) : P (List Expr) := if nodes.isEmpty ∨ isIndex nodes then functions I nodes else elements I nodes

/-- What the elements of a table are at first: `ref.null` where nothing is said. -/
def initial (I : Around) (rt : RefType) (nodes : List Node) : P Expr := if nodes.isEmpty then pure [.REF_NULL rt.heaptype] else expr I nodes

/-- `Telemlist_` -/
def elemlist (I : Around) (nodes : List Node) : P (RefType × List Expr) :=
  if isAt "func" nodes then do let es ← functions I (nodes.drop 1); pure (.REF none .FUNC, es)
  else do let (rt, rest) ← reftype I.scope nodes; let es ← elements I rest; pure (rt, es)

/-- The number 0 as an address. -/
def zero : AddrType → Expr
  | .I32 => [.CONST .I32 (0 : uN 32)]
  | .I64 => [.CONST .I64 (0 : uN 64)]

/-- Whether a number stands here. -/
def isNumberAt : List Node → Bool
  | .atom t :: _ => (nat? t.text.toList).isSome
  | _ => false

/-- The locals of a function. -/
def locals (s : Scope) (nodes : List Node) : P (List (ValType × Option Name) × List Node) := groups "local" (valtype s) nodes.length [] nodes

/-! ## The declarations -/

/-- A definition behind its keyword, its name and its inline exports. -/
def defined (s : Scope) (c : Counts) (source : List Char) (name : Option Name) (k : Extern) (nodes : List Node) : P (List Entry) :=
  let I : Around := ⟨s, [], []⟩
  match k with
  | .tag => do let (x, _, more) ← typeuse s nodes; done more; pure [{ decl := .TAG (.IDX x), names := [name] }]
  | .global => do let (gt, more) ← globaltype s nodes; let e ← expr I more; pure [{ decl := .GLOBAL gt e, names := [name] }]
  | .memory => match group? "data" (addrtype nodes).2 with
    | some (inside, more) => do
      done more
      let bytes ← strings inside
      let pages ← numbered 64 ((bytes.length + 65535) / 65536) source
      let x ← numbered 32 c.mems source
      pure [{ decl := .MEMORY (.PAGE (addrtype nodes).1 ⟨pages, some pages⟩ none), names := [name] }, { decl := .DATA bytes (.ACTIVE x (zero (addrtype nodes).1)), names := [none] }]
    | none => do let (mt, more) ← memtype nodes; done more; pure [{ decl := .MEMORY mt, names := [name] }]
  | .table =>
    if isNumberAt (addrtype nodes).2 then do
      let (tt, more) ← tabletype s nodes
      let e ← initial I tt.reftype more
      pure [{ decl := .TABLE tt e, names := [name] }]
    else do
      let (rt, more) ← reftype s (addrtype nodes).2
      match group? "elem" more with
      | some (inside, more) => do
        done more
        let es ← inTable I inside
        let n ← numbered 64 es.length source
        let x ← numbered 32 c.tables source
        pure [{ decl := .TABLE (.mk (addrtype nodes).1 ⟨n, some n⟩ rt) [.REF_NULL rt.heaptype], names := [name] }, { decl := .ELEM rt es (.ACTIVE x (zero (addrtype nodes).1)), names := [none] }]
      | none => unexpected more
  | .func => do
    let (x, params, more) ← typeuse s nodes
    let (ls, body) ← locals s more
    countable s x (ls.map (·.2)) source
    unique "local" (params ++ ls.map (·.2)) source
    let e ← expr ⟨s, params ++ ls.map (·.2), []⟩ body
    pure [{ decl := .FUNC x (ls.map fun l => .LOCAL l.1) e, names := [name] }]

/-- What stands behind the name of something that can be imported and exported: inline exports, and then an inline import or its definition. -/
def behindName (s : Scope) (c : Counts) (source : List Char) (name : Option Name) (k : Extern) : List Node → P (List Entry)
  | [] => defined s c source name k []
  | n :: ns => match group? "export" [n], group? "import" [n] with
    | some (inside, _), _ => do
      let (nm, more) ← Text.name inside
      done more
      let x ← numbered 32 (c.of k) source
      let es ← behindName s c source name k ns
      pure ({ decl := .EXPORT nm (k.idx x) } :: es)
    | none, some (inside, _) => do
      let (nm_1, more) ← Text.name inside
      let (nm_2, more) ← Text.name more
      done more
      let xt ← externtype s k ns
      pure [{ decl := .IMPORT nm_1 nm_2 xt, names := [name] }]
    | none, none => defined s c source name k (n :: ns)

/-- The items of an import of several things, and what stands behind them. -/
def itemsOf : List Node → List (List Node) × List Node
  | [] => ([], [])
  | n :: ns => match group? "item" [n] with
    | some (inside, _) => (inside :: (itemsOf ns).1, (itemsOf ns).2)
    | none => ([], n :: ns)

/-- `Texterntype_` with its name, and nothing behind it. -/
def external (s : Scope) : List Node → P (Option Name × ExternType)
  | [.list _ (.atom t :: inside)] => match externOf? t.text with
    | some k => do let xt ← externtype s k (id? inside).2; pure ((id? inside).1, xt)
    | none => unexpected [.atom t]
  | nodes => unexpected nodes

/-- An item with its type. -/
def importItem (s : Scope) (nm_1 : Name) (inside : List Node) : P Entry := do
  let (nm_2, more) ← name inside
  let (nm, xt) ← external s more
  pure { decl := .IMPORT nm_1 nm_2 xt, names := [nm] }

/-- An item whose type stands behind all of them. -/
def sharedItem (nm_1 : Name) (xt : ExternType) (inside : List Node) : P Entry := do
  let (nm_2, more) ← name inside
  done more
  pure { decl := .IMPORT nm_1 nm_2 xt, names := [none] }

/-- Whether an import brings several things at once: the second name is missing. -/
def isCompact : List Node → Bool
  | _ :: .atom _ :: _ => false
  | _ => true

/-- An import, or several from one module. -/
def importing (s : Scope) (nodes : List Node) : P (List Entry) := do
  let (nm_1, rest) ← name nodes
  if isCompact nodes then
    match (itemsOf rest).2 with
    | [] => (itemsOf rest).1.mapM (importItem s nm_1)
    | behind => do
      let (nm, xt) ← external s behind
      if nm.isSome then fail .sharedId ((behind.head?.map Node.source).getD [])
      (itemsOf rest).1.mapM (sharedItem nm_1 xt)
  else do let e ← importItem s nm_1 rest; pure [e]

/-- `Texport_` -/
def exporting (I : Around) (nodes : List Node) : P Entry := do
  let (nm, rest) ← name nodes
  match rest with
  | [.list _ (.atom t :: inside)] => match externOf? t.text with
    | some k => do let (x, more) ← I.index k.space inside; done more; pure { decl := .EXPORT nm (k.idx x) }
    | none => unexpected [.atom t]
  | nodes => unexpected nodes

/-- `Tdata_` behind its name. -/
def dataOf (I : Around) (name : Option Name) (nodes : List Node) : P Entry := do
  let isPassive : Bool := match nodes with | .list _ _ :: _ => false | _ => true
  if isPassive then do let bytes ← strings nodes; pure { decl := .DATA bytes .PASSIVE, names := [name] }
  else do
    let (x, rest) ← useOr0 I "memory" .memidx nodes
    let (e, rest) ← exprIn I "offset" rest
    let bytes ← strings rest
    pure { decl := .DATA bytes (.ACTIVE x e), names := [name] }

/-- Whether an element segment begins with its elements: with their type, or with `func`. -/
def isElemlist : List Node → Bool
  | .list _ (.atom t :: _) :: _ => t.text == "ref"
  | .list _ _ :: _ => false
  | _ => true

/-- `Telem_` behind its name. -/
def elemOf (I : Around) (name : Option Name) (nodes : List Node) : P Entry :=
  if isAt "declare" nodes then do let (rt, es) ← elemlist I (nodes.drop 1); pure { decl := .ELEM rt es .DECLARE, names := [name] }
  else if isElemlist nodes then do let (rt, es) ← elemlist I nodes; pure { decl := .ELEM rt es .PASSIVE, names := [name] }
  else do
    let (x, rest) ← useOr0 I "table" .tableidx nodes
    let (e, rest) ← exprIn I "offset" rest
    -- Functions can stand there by themselves only where no table does.
    if (group? "table" nodes).isNone ∧ (rest.isEmpty ∨ isIndex rest) then do let es ← functions I rest; pure { decl := .ELEM (.REF none .FUNC) es (.ACTIVE x e), names := [name] }
    else do let (rt, es) ← elemlist I rest; pure { decl := .ELEM rt es (.ACTIVE x e), names := [name] }

/-- What a declaration adds to a module. -/
def entries (s : Scope) (c : Counts) (d : Declaration) : P (List Entry) :=
  let I : Around := ⟨s, [], []⟩
  match externOf? d.word with
  | some k => behindName s c d.source (id? d.nodes).1 k (id? d.nodes).2
  | none =>
    if d.word = "type" ∨ d.word = "rec" then do let (rt, fields) ← recursive s d; pure [{ decl := .TYPE rt, names := (typedefs d).map fun nodes => (id? nodes).1, fields }]
    else if d.word = "import" then importing s d.nodes
    else if d.word = "export" then do let e ← exporting I d.nodes; pure [e]
    else if d.word = "start" then do let (x, more) ← I.index .funcidx d.nodes; done more; pure [{ decl := .START x }]
    else if d.word = "data" then do let e ← dataOf I (id? d.nodes).1 (id? d.nodes).2; pure [e]
    else if d.word = "elem" then do let e ← elemOf I (id? d.nodes).1 (id? d.nodes).2; pure [e]
    else unexpected [.atom ⟨d.word, .word, d.source⟩]

end Wasm.Text
