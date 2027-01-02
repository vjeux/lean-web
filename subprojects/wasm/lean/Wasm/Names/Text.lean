import Wasm.Names.Spaces
import Wasm.Text.Parser

/-!
# The name annotations of a text

`(@name "…")` gives a name to whatever has an identifier in the text format. The proposal for an extended name section allows it for labels, tables, memories, globals and segments, too, so that a text can say
everything that its name section says. `names` reads the annotations of a text into the names that such a section would have, and says which annotation is none, or stands where it cannot (spec 016 FR17).
-/

namespace Wasm.Extended

open Wasm.Text

/-- What can have a name annotation: "wherever the text format allows binding occurrences of identifiers". The productions for the seven of release 3.0 are in `Wasm.Named`. -/
inductive Named where
  | module
  /-- "on a function definition or function import, directly after the `func` keyword, or if present, after the following function identifier" -/
  | function
  /-- "on a parameter declaration, directly after the `param` keyword, or if present, after the following parameter identifier" -/
  | parameter
  | local_
  /-- "on a label, directly after the identifier, if present"

    | \production{label name annotation} & \Tlabelnameannot &::=&
    | \Tnameannot \\
-/
  | label
  /-- "on a type definition, directly after the `type` keyword, or if present, after the following type identifier" -/
  | type
  /-- "on a table definition or table import, directly after the `table` keyword, or if present, after the following table identifier"

    | \production{table name annotation} & \Ttablenameannot &::=&
-/
  | table
  /-- "on a memory definition or memory import, directly after the `memory` keyword, or if present, after the following memory identifier"

    | \production{memory name annotation} & \Tmemorynameannot &::=&
-/
  | memory
  /-- "on a global definition or global import, directly after the `global` keyword, or if present, after the following global identifier"

    | \production{global name annotation} & \Tglobalnameannot &::=&
-/
  | global
  /-- "on an element segment definition, directly after the `elem` keyword, or if present, after the following element segment identifier"

    | \production{element segment name annotation} & \Telemnameannot &::=&
-/
  | elem
  /-- "on a data segment definition, directly after the `data` keyword, or if present, after the following data segment identifier"

    | \production{data segment name annotation} & \Tdatanameannot &::=&
-/
  | data
  | field
  | tag
deriving DecidableEq, Repr

def Named.text : Named → String
  | .module => "module" | .function => "function" | .parameter => "parameter" | .local_ => "local" | .label => "label" | .type => "type" | .table => "table" | .memory => "memory"
  | .global => "global" | .elem => "element segment" | .data => "data segment" | .field => "field" | .tag => "tag"

/-! ## Annotations among the nodes -/

/-- Whether a node is an annotation. -/
def isNote : Node → Bool
  | .list _ (.atom ⟨_, .annotation _, _⟩ :: _) => true
  | _ => false

mutual
/-- A node without the annotations in it, as the parser reads it: these "do not contribute to, or otherwise affect, the WebAssembly semantics". -/
def unnoted : Node → Node
  | .atom t => .atom t
  | .list source nodes => .list source (unnotedAll nodes)
def unnotedAll : List Node → List Node
  | [] => []
  | n :: ns => if isNote n then unnotedAll ns else unnoted n :: unnotedAll ns
end

mutual
/-- A node with no other annotations than those for names. -/
def onlyNames : Node → Node
  | .atom t => .atom t
  | .list source nodes => .list source (onlyNamesAll nodes)
def onlyNamesAll : List Node → List Node
  | [] => []
  | n :: ns => match n with
    | .list source (.atom ⟨text, .annotation id, s⟩ :: inside) => if id = "name".toList then .list source (.atom ⟨text, .annotation id, s⟩ :: inside) :: onlyNamesAll ns else onlyNamesAll ns
    | n => onlyNames n :: onlyNamesAll ns
end

/-- What is in a name annotation, and where it begins. -/
def note? : Node → Option (List Char × List Node)
  | .list source (.atom ⟨_, .annotation _, _⟩ :: inside) => some (source, inside)
  | _ => none

/-- `Tnameannot`: exactly one string, which is a name in UTF-8. -/
def nameIn (source : List Char) : List Node → Except Fault Name
  | [.atom ⟨_, .string bytes, s⟩] => match nameOf bytes with
    | some nm => .ok nm
    | none => .error ⟨.utf8, s⟩
  | .atom ⟨_, .string _, _⟩ :: n :: _ => .error ⟨.unexpectedToken (match n with | .atom t => t.text | .list _ _ => "("), n.source⟩
  | _ => .error ⟨.nameExpected, source⟩

/-- What is behind the keyword of something that can have a name: its name, and the nodes behind that. "If both an identifier and a name annotation are given, the annotation is expected *after* the identifier", and
"at most one name annotation may be given per binding". With `ids` an identifier is a name, too, over which the annotation takes precedence. -/
def binding (ids : Bool) (what : Named) (nodes : List Node) : Except Fault (Option Name × List Node) := do
  let (id, rest) := id? nodes
  let shown (annotation : Option Name) : Option Name := shownName (if ids then id else none) annotation
  match rest with
  | [] => pure (shown none, [])
  | n :: behind => match note? n with
    | none => pure (shown none, rest)
    | some (source, inside) => do
      let nm ← nameIn source inside
      match behind.head?.bind note? with
      | some (source, _) => throw ⟨.severalNames what.text, source⟩
      | none => if (id? behind).1.isSome then throw ⟨.misplacedName, source⟩ else pure (shown (some nm), behind)

/-! ## Labels, and everything that has no names -/

/-- The labels of an instruction sequence, the last one first behind those that are there. "Labels are indexed in the order they appear in the function body", which is that of the instructions as they are run: what is folded into
an `if` comes before it. An annotation anywhere else than at a label is misplaced, and "places where identifiers are allowed" are none for the parameters of block types and `call_indirect`. -/
def labelsOf (ids : Bool) : (fuel : Nat) → (acc : List (Option Name)) → List Node → Except Fault (List (Option Name))
  | _, acc, [] => pure acc
  | 0, _, n :: _ => throw ⟨.unexpectedToken "", n.source⟩
  | k + 1, acc, n :: rest => match n with
    | .atom ⟨text, .word, _⟩ => if isBlockWord text then do
        let (nm, rest) ← binding ids .label rest
        labelsOf ids k (nm :: acc) rest
      else labelsOf ids k acc rest
    | .atom _ => labelsOf ids k acc rest
    | .list source inside => do
      if isNote n then throw ⟨.misplacedName, source⟩
      let acc ← match inside with
        | .atom ⟨text, .word, _⟩ :: more =>
          if isBlockWord text then do
            let (nm, more) ← binding ids .label more
            if text == "if" then do
              let isBefore (n : Node) : Bool := (group? "then" [n]).isNone
              let acc ← labelsOf ids k acc (more.takeWhile isBefore)
              labelsOf ids k (nm :: acc) (more.dropWhile isBefore)
            else labelsOf ids k (nm :: acc) more
          else if text == "param" && more.any isNote then throw ⟨.parameterName, source⟩
          else labelsOf ids k acc more
        | inside => labelsOf ids k acc inside
      labelsOf ids k acc rest

/-- All of these nodes. -/
def labels (ids : Bool) (nodes : List Node) : Except Fault (List (Option Name)) := do pure (← labelsOf ids (sizes nodes) [] nodes).reverse

/-- Nothing here can have a name, but the labels in an expression that is no function's. -/
def nothing (nodes : List Node) : Except Fault Unit := do let _ ← labels false nodes

/-! ## Declarations -/

/-- Groups like `(param $x (@name "x") i32)`: for each parameter, local or field its name, and what stands behind them. An annotation "may only be placed on a declaration that declares exactly one". -/
def declared (ids : Bool) (word : String) (what : Named) (acc : List (Option Name)) : List Node → Except Fault (List (Option Name) × List Node)
  | [] => pure (acc, [])
  | n :: rest => match group? word [n] with
    | none => pure (acc, n :: rest)
    | some (inside, _) => do
      let (nm, types) ← binding ids what inside
      nothing types
      if inside.any isNote ∧ types.length ≠ 1 then throw ⟨.severalDeclared what.text, n.source⟩
      declared ids word what (acc ++ (if types.length = 1 then [nm] else types.map fun _ => none)) rest

/-- Behind groups that begin with one of these words, and have no names. -/
def behindGroups (words : List String) : List Node → Except Fault (List Node)
  | [] => pure []
  | n :: rest => if words.any fun word => (group? word [n]).isSome then do nothing [n]; behindGroups words rest else pure (n :: rest)

/-- The names of the parameters of a type use, and what stands behind it. -/
def typeuseNames (ids : Bool) (nodes : List Node) : Except Fault (List (Option Name) × List Node) := do
  let (parameters, rest) ← declared ids "param" .parameter [] (← behindGroups ["export", "import", "type"] nodes)
  pure (parameters, ← behindGroups ["result"] rest)

/-- The names of the fields of a structure type, or of the parameters of a function type. -/
def typeNames (ids : Bool) (nodes : List Node) : Except Fault (List (Option Name) × List (Option Name)) := do
  -- In `(sub final $a (…))` the type is the last one, behind nothing but words and indices.
  let isAtom : Node → Bool | .atom _ => true | _ => false
  let nodes := match group? "sub" nodes with
    | some (inside, []) => inside.dropWhile isAtom
    | _ => nodes
  match nodes with
  | [.list _ (.atom ⟨"struct", .word, _⟩ :: inside)] => do let (fields, rest) ← declared ids "field" .field [] inside; nothing rest; pure (fields, [])
  | [.list _ (.atom ⟨"func", .word, _⟩ :: inside)] => do let (parameters, rest) ← declared ids "param" .parameter [] inside; nothing rest; pure ([], parameters)
  | nodes => do nothing nodes; pure ([], [])

/-- The names of what a text declares, each kind in the order of its indices: no import stands behind a definition. What has none is there without one. -/
structure Declared where
  types : Array (Option Name × List (Option Name) × List (Option Name)) := #[]
  functions : Array (Option Name × List (Option Name) × List (Option Name) × List (Option Name)) := #[]
  tables : Array (Option Name) := #[]
  memories : Array (Option Name) := #[]
  globals : Array (Option Name) := #[]
  elems : Array (Option Name) := #[]
  datas : Array (Option Name) := #[]
  tags : Array (Option Name × List (Option Name)) := #[]

/-- With something that can be imported, by its keyword. -/
def Declared.thing (ids : Bool) (d : Declared) (word : String) (inside : List Node) : Except Fault Declared := match word with
  | "func" => do
    let (nm, rest) ← binding ids .function inside
    let (parameters, rest) ← typeuseNames ids rest
    let (locals, rest) ← declared ids "local" .local_ [] rest
    pure { d with functions := d.functions.push (nm, parameters, locals, ← labels ids rest) }
  | "tag" => do
    let (nm, rest) ← binding ids .tag inside
    let (parameters, rest) ← typeuseNames ids rest
    nothing rest
    pure { d with tags := d.tags.push (nm, parameters) }
  | "table" => do
    let (nm, rest) ← binding ids .table inside
    nothing rest
    -- A table or a memory with its contents has a segment without a name.
    let more := if (rest.any fun n => (group? "elem" [n]).isSome) ∧ ¬(rest.any fun n => (group? "import" [n]).isSome) then d.elems.push none else d.elems
    pure { d with tables := d.tables.push nm, elems := more }
  | "memory" => do
    let (nm, rest) ← binding ids .memory inside
    nothing rest
    pure { d with memories := d.memories.push nm, datas := if rest.any fun n => (group? "data" [n]).isSome then d.datas.push none else d.datas }
  | "global" => do let (nm, rest) ← binding ids .global inside; nothing rest; pure { d with globals := d.globals.push nm }
  | _ => do nothing inside; pure d

/-- With a declaration. -/
def Declared.add (ids : Bool) (d : Declared) (n : Node) : Except Fault Declared := do
  let type (d : Declared) (n : Node) : Except Fault Declared := match group? "type" [n] with
    | some (inside, _) => do let (nm, rest) ← binding ids .type inside; pure { d with types := d.types.push (nm, ← typeNames ids rest) }
    | none => do nothing [n]; pure d
  match n with
  | .list _ (.atom ⟨word, .word, _⟩ :: inside) => match word with
    | "type" => type d n
    | "rec" => inside.foldlM type d
    | "import" => do
      match inside.findSome? note? with
      | some (source, _) => throw ⟨.misplacedName, source⟩
      | none =>
        -- The items of an import of several things, each with the type that stands behind all of them.
        let all := if isCompact inside then (itemsOf (inside.drop 1)).1.flatMap fun item => item ++ (itemsOf (inside.drop 1)).2 else inside
        all.foldlM (init := d) fun d n => match n with
          | .list _ (.atom ⟨word, .word, _⟩ :: inside) => d.thing ids word inside
          | n => do nothing [n]; pure d
    | "elem" => do let (nm, rest) ← binding ids .elem inside; nothing rest; pure { d with elems := d.elems.push nm }
    | "data" => do let (nm, rest) ← binding ids .data inside; nothing rest; pure { d with datas := d.datas.push nm }
    | word => d.thing ids word inside
  | n => do nothing [n]; pure d

/-! ## The names of a text -/

/-- The names among these, the first of which has the index `first`. -/
def mapOf (first : Nat) (names : List (Option Name)) : NameMap := (names.zipIdx first).filterMap fun (nm?, i) => nm?.map fun nm => (BitVec.ofNat 32 i, nm)

/-- A subsection, if something has a name. -/
def subsection {α : Type} (m : List α) : Option (List α) := if m.isEmpty then none else some m

def namemapOf (names : List (Option Name)) : Option NameMap := subsection (mapOf 0 names)

def indirectOf (maps : List NameMap) : Option IndirectNameMap := subsection (maps.zipIdx.filterMap fun (m, i) => if m.isEmpty then none else some (BitVec.ofNat 32 i, m))

/-- What the name section of a module says that has these names. The locals of a function come behind its parameters, which its type has where the text only names that. -/
def Declared.section_ (d : Declared) (m : Module) (name : Option Name) : NameSection :=
  let C := moduleContext m
  let parameters := (Extended.functions m).map fun (tu, _) => (signature C tu).1.length
  { module := name, functions := namemapOf (d.functions.toList.map (·.1))
    locals := indirectOf ((d.functions.toList.zip parameters).map fun ((_, ps, ls, _), first) => mapOf 0 ps ++ mapOf first ls)
    labels := indirectOf (d.functions.toList.map fun (_, _, _, labels) => mapOf 0 labels)
    types := namemapOf (d.types.toList.map (·.1)), tables := namemapOf d.tables.toList, memories := namemapOf d.memories.toList, globals := namemapOf d.globals.toList
    elems := namemapOf d.elems.toList, datas := namemapOf d.datas.toList, fields := indirectOf (d.types.toList.map fun (_, fields, _) => mapOf 0 fields)
    tags := namemapOf (d.tags.toList.map (·.1)), parameters := indirectOf (d.types.toList.map fun (_, _, ps) => mapOf 0 ps)
    tagParameters := indirectOf (d.tags.toList.map fun (_, ps) => mapOf 0 ps) }

/-- What the annotations of a text say of names: that of the module, and those of what it declares. The nodes have their annotations. With `ids` identifiers are names, too. -/
def declaredIn (nodes : List Node) (ids : Bool := false) : Except Fault (Option Name × Declared) := do
  let (name, fields) ← match onlyNamesAll nodes with
    | [.list _ (.atom ⟨"module", .word, _⟩ :: inside)] => binding ids .module inside
    | nodes => pure (none, nodes)
  pure (name, ← fields.foldlM (Declared.add ids) {})

/-- The names that the annotations of a text give to what is in its module `m`; with `ids` also those that identifiers give. -/
def namesOf (m : Module) (nodes : List Node) (ids : Bool := false) : Except Fault NameSection := do
  let (name, declared) ← declaredIn nodes ids
  pure (declared.section_ m name)

/-- A module in the text format with its names, or what is wrong with it. A module whose annotations are wrong is a module nevertheless, which `Wasm.Text.parse` reads. -/
def ofText (source : List Char) (f : Features := {}) (ids : Bool := false) : Except Fault (Module × NameSection) := do
  let nodes ← nodesOf source (keep := true)
  let (_, m) ← moduleOfNodes (unnotedAll nodes) f
  pure (m, ← namesOf m nodes ids)

end Wasm.Extended
