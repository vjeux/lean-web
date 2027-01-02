import Wasm.Text.Inserted
import Wasm.Text.Listed

/-!
# The modules of a text

A module can use what it declares later, so it is read in four steps: the first one collects the names of each kind from all declarations; the second one reads the types; the third one inserts a type at the end for each type use
without an index that needs one; and the fourth one reads everything else in its order, where every type is there (spec 016 FR2).
-/

namespace Wasm.Text

/-! ## The names of a module -/

/-- What stands behind the inline exports and the inline import of something. -/
def behindDots : List Node → List Node
  | [] => []
  | n :: ns => if (group? "export" [n]).isSome ∨ (group? "import" [n]).isSome then behindDots ns else n :: ns

/-- The segment that a memory or a table with its contents adds, which has no name. -/
def segmentIn (k : Extern) (nodes : List Node) : List (Slot × Option Name) :=
  if k = .memory ∧ (group? "data" (addrtype (behindDots nodes)).2).isSome then [(.data, none)]
  else if k = .table ∧ (group? "elem" ((addrtype (behindDots nodes)).2.drop 1)).isSome then [(.elem, none)]
  else []

/-- The name of something behind an import's names. -/
def externName (k? : Option Extern) (nm : Option Name) : List (Slot × Option Name) := (k?.map fun k => (k.slot, nm)).toList

/-- The name of an external type. -/
def externNames : List Node → List (Slot × Option Name)
  | [.list _ (.atom t :: inside)] => externName (externOf? t.text) (id? inside).1
  | _ => []

/-- The names that a declaration adds, each with the list that it is in, without reading what else it says. -/
def namesIn (d : Declaration) : List (Slot × Option Name) :=
  match externOf? d.word with
  | some k => (k.slot, (id? d.nodes).1) :: segmentIn k (id? d.nodes).2
  | none =>
    if d.word = "type" ∨ d.word = "rec" then (typedefs d).map fun nodes => (.type, (id? nodes).1)
    else if d.word = "import" then
      if isCompact d.nodes then
        if (itemsOf (d.nodes.drop 1)).2.isEmpty then (itemsOf (d.nodes.drop 1)).1.flatMap fun inside => externNames (inside.drop 1)
        else (itemsOf (d.nodes.drop 1)).1.flatMap fun _ => (externNames (itemsOf (d.nodes.drop 1)).2).map fun p => (p.1, none)
      else externNames (d.nodes.drop 2)
    else if d.word = "data" then [(.data, (id? d.nodes).1)]
    else if d.word = "elem" then [(.elem, (id? d.nodes).1)]
    else []

/-- The names of one list. -/
def namesFor (slot : Slot) (all : List (Slot × Option Name)) : List (Option Name) := all.filterMap fun p => if p.1 = slot then some p.2 else none

/-- All names, in the order of the declarations. No name may be there twice in one list. -/
def scopeOf (ds : List Declaration) : P Scope := do
  let all := ds.flatMap namesIn
  let s : Scope := ⟨namesFor .type all, namesFor .tag all, namesFor .global all, namesFor .memory all, namesFor .table all, namesFor .func all, namesFor .data all, namesFor .elem all, [], #[]⟩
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

/-! ## The type uses without an index -/

/-- The type use in front of these nodes, if it has no index. -/
def useOf (nodes : List Node) : List Use := if (group? "type" nodes).isSome then [] else [(false, nodes)]

/-- The type use of an external type without an index. -/
def externUse : List Node → List Use
  | [.list _ (.atom t :: inside)] => if t.text = "func" ∨ t.text = "tag" then useOf (behindId inside) else []
  | _ => []

/-- The type uses without an index of a declaration, in the order in which they appear once all abbreviations are expanded. A type that stands behind several items is used by each of them, and defined also where there is none. -/
def usesOf (d : Declaration) : List Use :=
  if d.word = "func" ∨ d.word = "tag" then useOf (behindDots (behindId d.nodes)) ++ (usesAll [] (behindDots (behindId d.nodes))).reverse
  else if d.word = "import" then
    if isCompact d.nodes then
      if (itemsOf (d.nodes.drop 1)).2.isEmpty then (itemsOf (d.nodes.drop 1)).1.flatMap fun inside => externUse (inside.drop 1) else externUse (itemsOf (d.nodes.drop 1)).2
    else externUse (d.nodes.drop 2)
  else if d.word = "global" ∨ d.word = "memory" ∨ d.word = "table" ∨ d.word = "data" ∨ d.word = "elem" then (usesAll [] d.nodes).reverse
  else []

/-! ## The module -/

/-- The module with these declarations. -/
def moduleWith (ds : List Decl) : Module :=
  .MODULE (Spec.typesd ds) (Spec.importsd ds) (Spec.tagsd ds) (Spec.globalsd ds) (Spec.memsd ds) (Spec.tablesd ds) (Spec.funcsd ds) (Spec.datasd ds) (Spec.elemsd ds) (Spec.startsd ds).head? (Spec.exportsd ds)

/-- Whether a declaration defines types. -/
def definesTypes (d : Declaration) : Bool := d.word = "type" ∨ d.word = "rec"

/-- The recursive type that a definition is of. -/
def recOf : Option DefType → Option RecType
  | some (.DEF rt _) => some rt
  | none => none

/-- A function type that is inserted is a definition like others, so it has less than 2^32 parameters and results (`Tcomptype_`). -/
def fewIn (source : List Char) : RecType → P Unit
  | .REC [.SUB _ _ (.FUNC t_1s t_2s)] => do few t_1s [.list source []]; few t_2s [.list source []]
  | _ => pure ()

/-- The scope of a module with the types that are written and those that are inserted. These have no name, and no fields with names. -/
def withTypesOf (s : Scope) (fields : List (List (Option Name))) (defs : Array (Option DefType)) (added : List RecType) : Scope :=
  { s with types := s.types ++ added.map fun _ => none, fields := fields ++ added.map fun _ => noFields, defs }

/-- The module with these declarations. -/
def moduleOf (nodes : List Node) : P Module := do
  let ds ← nodes.mapM declaration
  let s ← scopeOf ds
  let source := (ds.getLast?.map (·.source)).getD []
  let types ← (ds.filter definesTypes).mapM (recursive s)
  let fields := types.flatMap (·.2)
  fields.forM fun names => unique "field" names source
  let written := (types.flatMap fun t => definitions t.1).toArray
  let defs := insertTypes s written (ds.flatMap usesOf)
  let added := (defs.toList.drop written.size).filterMap recOf
  added.forM (fewIn source)
  let es ← allEntries (withTypesOf s fields defs added) {} {} [] ds
  pure (moduleWith (es.map (·.decl) ++ added.map .TYPE))

/-- Of two mistakes the one that comes first in the text. What is wrong with names shows only once all of it is read, so a word that no grammar has comes before that. -/
def mistakeOf (nodes : List Node) (e : Fault) : Fault :=
  match reservedIn? nodes with
  | none => e
  | some t => match e with
    | ⟨.unexpectedToken _, source⟩ => if source.length > t.source.length then e else ⟨unknownWord t.text, t.source⟩
    | _ => ⟨unknownWord t.text, t.source⟩

def firstMistake {α : Type} (nodes : List Node) (answer : Except Fault α) : Except Fault α := answer.mapError (mistakeOf nodes)

/-- What is in the brackets of a module, if they are there. -/
def moduleIn? : List Node → Option (List Node)
  | [.list _ (.atom t :: inside)] => if t.text = "module" then some inside else none
  | _ => none

/-- `Tmodule` in the language with all proposals: the name that the text gives it, and the module. "In a source file, the toplevel `(module …)` surrounding the module body may be omitted." -/
def moduleOfAll (nodes : List Node) : Except Fault (Option Name × Module) :=
  match moduleIn? nodes with
  | some inside => firstMistake (id? inside).2 ((moduleOf (id? inside).2).map fun m => ((id? inside).1, m))
  | none => firstMistake nodes ((moduleOf nodes).map fun m => (none, m))

/-! ## With some proposals on -/

/-- The first import of several things at once, from its bracket on. -/
def compactIn? (nodes : List Node) : Option (List Char) :=
  ((moduleIn? nodes).getD nodes).findSome? fun
    | .list source (.atom t :: inside) => if t.text = "import" ∧ isCompact inside then some source else none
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

/-- What a module has that it cannot have where these proposals are on. -/
def notWith (f : Features) (nodes : List Node) (m : Module) : Option Fault :=
  match f.missing m, compactIn? nodes with
  | some p, _ => some ⟨.needs p, (wordOfAny? p nodes).getD []⟩
  | none, some source => if f.compactImports = false then some ⟨.needs .compactImports, source⟩ else if m.uses .legacyExceptions then some ⟨.legacyBeside, source⟩ else none
  | none, none =>
    if m.uses .legacyExceptions then
      if m.uses .threads then some ⟨.legacyBeside, (wordOfAny? .threads nodes).getD []⟩ else if m.uses .wideArithmetic then some ⟨.legacyBeside, (wordOfAny? .wideArithmetic nodes).getD []⟩ else none
    else none

/-- `Tmodule`: the name that the text gives it, and the module, where these proposals are on. Without one that is release 3.0. -/
def moduleOfNodes (nodes : List Node) (f : Features := {}) : Except Fault (Option Name × Module) := do
  let (name, m) ← moduleOfAll nodes
  match notWith f nodes m with
  | some e => .error e
  | none => .ok (name, m)

/-- The nodes of a text, with its annotations if somebody wants to `keep` them. -/
def nodesOf (source : List Char) (keep : Bool := false) : Except Fault (List Node) := do nodesFrom [] [] (← tokens source keep)

/-- A module in the text format, or what is wrong with it and where (spec 016 FR2, FR4, FR12). -/
def parse (source : String) (f : Features := {}) : Except Error Module :=
  let cs := source.toList
  match nodesOf cs >>= (moduleOfNodes · f) with
  | .ok (_, m) => .ok m
  | .error ⟨why, rest⟩ => .error ⟨why, cs.length - rest.length⟩

end Wasm.Text
