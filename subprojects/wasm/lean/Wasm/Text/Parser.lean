import Wasm.Text.Inserted
import Wasm.Text.Listed

/-!
# The modules of a text

A module can use what it declares later, so it is read in four steps: the first one collects the names of each kind from all declarations; the second one reads the types; the third one inserts a type at the end for each type use
without an index that needs one; and the fourth one reads everything else in its order, where every type is there (spec 016 FR2).
-/

namespace Wasm.Text

/-! ## The names of a module -/

/-- The name of something behind an import's names. -/
def externName (k? : Option Extern) (nm : Option Name) : List (Slot × Option Name) := (k?.map fun k => (k.slot, nm)).toList

/-- The names that a declaration adds, each with the list that it is in, without reading what else it says. A table or a memory with its contents adds a segment, too. -/
def namesIn (d : Declaration) : List (Slot × Option Name) :=
  match externOf? d.word with
  | some k => (k.slot, (id? d.nodes).1) :: (if k = .memory ∧ (d.nodes.any fun n => (group? "data" [n]).isSome) then [(.data, none)] else if k = .table ∧ (d.nodes.any fun n => (group? "elem" [n]).isSome) then [(.elem, none)] else [])
  | none =>
    if d.word = "type" ∨ d.word = "rec" then (typedefs d).map fun nodes => (.type, (id? nodes).1)
    else if d.word = "import" then
      let named : List Node → List (Slot × Option Name)
        | [.list _ (.atom t :: inside)] => externName (externOf? t.text) (id? inside).1
        | _ => []
      if isCompact d.nodes then
        let (items, behind) := itemsOf (d.nodes.drop 1)
        if behind.isEmpty then items.flatMap fun inside => named (inside.drop 1) else items.flatMap fun _ => (named behind).map fun p => (p.1, none)
      else named (d.nodes.drop 2)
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

/-- What stands behind the inline exports and the inline import of a function or a tag. -/
def behindDots : List Node → List Node
  | [] => []
  | n :: ns => if (group? "export" [n]).isSome ∨ (group? "import" [n]).isSome then behindDots ns else n :: ns

/-- The type use of an external type without an index. -/
def externUse : List Node → List Use
  | [.list _ (.atom t :: inside)] => if t.text = "func" ∨ t.text = "tag" then useOf (behindId inside) else []
  | _ => []

/-- The type uses without an index of a declaration, in the order in which they appear once all abbreviations are expanded. A type that stands behind several items is used by each of them, and defined also where there is none. -/
def usesOf (d : Declaration) : List Use :=
  match d.word with
  | "type" | "rec" | "export" | "start" => []
  | "import" =>
    if isCompact d.nodes then
      let (items, behind) := itemsOf (d.nodes.drop 1)
      if behind.isEmpty then items.flatMap fun inside => externUse (inside.drop 1) else externUse behind
    else externUse (d.nodes.drop 2)
  | "func" | "tag" =>
    let rest := behindDots (behindId d.nodes)
    (usesAll (useOf rest) rest).reverse
  | _ => (usesAll [] d.nodes).reverse

/-! ## The module -/

/-- The module with these declarations. -/
def moduleWith (ds : List Decl) : Module :=
  .MODULE (Spec.typesd ds) (Spec.importsd ds) (Spec.tagsd ds) (Spec.globalsd ds) (Spec.memsd ds) (Spec.tablesd ds) (Spec.funcsd ds) (Spec.datasd ds) (Spec.elemsd ds) (Spec.startsd ds).head? (Spec.exportsd ds)

/-- The module with these declarations. A type that is inserted has no name, and no fields with names. -/
def moduleOf (nodes : List Node) : P Module := do
  let ds ← nodes.mapM declaration
  let s ← scopeOf ds
  let types ← (ds.filter fun d => d.word = "type" ∨ d.word = "rec").mapM (recursive s)
  let fields := (types.map (·.2)).flatten
  fields.forM fun names => unique "field" names ((ds.getLast?.map (·.source)).getD [])
  let written := (types.flatMap fun t => definitions t.1).toArray
  let defs := insertTypes s written (ds.flatMap usesOf)
  let added := (defs.toList.drop written.size).filterMap fun
    | some (.DEF rt _) => some rt
    | none => none
  let s := { s with types := s.types ++ added.map fun _ => none, fields := fields ++ added.map fun _ => noFields, defs }
  let es ← allEntries s {} {} [] ds
  pure (moduleWith (es.map (·.decl) ++ added.map .TYPE))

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
    | .list source (.atom ⟨"import", .word, _⟩ :: inside) => if isCompact inside then some source else none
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
