import Rust.Names.Builtins

/-!
# From files to modules (items, items.mod, names.resolution.expansion)

"Expansion-time name resolution is the stage of name resolution necessary to complete macro expansion and fully generate a crate's AST." (names.resolution.expansion.intro) Items are collected
in the order of the text, and an invocation is put aside until its macro can be found. What it expands to is collected where it stood.
-/

namespace Rust.Names

open Grammar Grammar.Reference Lexer Syntax

/-- How deep paths, modules and expansions may go into each other. -/
def deep : Nat := 400

/-- The words of a file, and where it begins. All files are numbered one behind the other, so that a place says which one it's in. `rule` is the one that a file breaks that isn't there. -/
def wordsOfFile (crate : Crate) (path : String) (rule : String) (offset : Nat) (hasShebang : Bool := true) : M (Array Word × Nat) := do
  let some bytes := (← get).files[path]? | refuse rule offset
  let grammar ← grammarOf crate.edition crate.isLibrary
  let world ← get
  let start := (world.sources.back?.map fun file => file.start + file.size + 1).getD 1
  set { world with sources := world.sources.push ⟨path, start, bytes.size⟩ }
  let characters ← ofChecked (charactersOf crate.edition identifiers bytes hasShebang)
  let all ← ofChecked (tokens crate.edition identifiers characters crate.isLibrary grammar.begins)
  let all := all.map fun token => { token with offset := token.offset + start }
  /- The documentation of the library is long, and nothing that runs asks for it. -/
  let all := if crate.isLibrary then all.filter fun token => token.doc?.isNone else all
  return (← ofChecked (wordsOf grammar.classes all), start)

/-- Read a file as the contents of a module. What is no such contents breaks `syntaxRule`. -/
def readSource (crate : Crate) (path : String) (rule : String := "items.mod.outlined.search") (offset : Nat := 0) (syntaxRule : String := unit .Crate) : M Node := do
  let (words, start) ← wordsOfFile crate path rule offset
  let grammar ← grammarOf crate.edition crate.isLibrary
  match read grammar .Crate words with
  | .ok tree =>
    if !crate.isLibrary then
      if let some (rule, place) := wrongAsRead? (fun _ => crate.edition) false tree then refuse rule place
      if let some (rule, place) := (attributesBelow tree).findSome? (wrongLintsAsRead? grammar) then refuse rule place
    return tree
  | .error i => refuse syntaxRule (match words[i]? with
    | some (.token own _ _) => own.offset
    | _ => start)

/-- Read words as any number of one production. -/
def readMany (grammar : Ready.Grammar) (n : Name) (words : Array Word) : Except Nat (List Node) :=
  let depth := (words.size + 1) * 400
  let (all, memo) := run grammar words (parse grammar words depth) .free 1000 (.many (.name n true)) { trees := [], to := 0 } { known := Array.replicate (words.size + 1) [] }
  match all.find? (·.to == words.size * 64) with
  | some found =>
    let trees := found.trees.reverse
    if areValid grammar.isOne (ruleOf grammar.edition grammar.isLibrary) trees then .ok trees else .error 0
  | none => .error (memo.furthest / 64)

/-- One import of a `use` declaration. -/
inductive UseLeaf where
  | one (path : Path) (name : Option String) (isSelf : Bool) (offset : Nat)
  | glob (path : Path) (offset : Nat)
  /-- "An empty brace does not import anything, though the leading path is validated that it is accessible." (items.use.multiple-syntax.empty) -/
  | nothing (path : Path) (offset : Nat)
  /-- A form that a rule forbids. -/
  | wrong (rule : String) (offset : Nat)

/-- The rule by which an import has to say with `as` what it binds (items.use.restrictions). -/
def needsName? (path : Path) : Option String :=
  match path.names.getLast? with
  | none => none
  | some last =>
    if last.isWord "crate" then some "items.use.restrictions.crate-alias"
    else if last.name == "$crate" then some "items.use.restrictions.macro-crate-alias"
    else if last.isWord "self" then some "items.use.restrictions.self-alias"
    else if last.isWord "super" then some "items.use.restrictions.super-alias"
    else none

/-- The rule that a path breaks by where its keywords stand (paths.qualifiers). "`super` may be repeated several times after the first `super` or `self`" (paths.qualifiers.super.repetition). -/
def misplaced? (path : Path) : Option String :=
  let isUp (own : Ident) := own.isWord "super"
  let behind := match path.names with
    | first :: rest => if !path.isGlobal && (first.isWord "self" || isUp first) then rest.dropWhile isUp else if path.isGlobal then first :: rest else rest
    | [] => []
  behind.findSome? fun own =>
    if own.isWord "super" then some "paths.qualifiers.super.allowed-positions"
    else if own.isWord "crate" then some "paths.qualifiers.crate.allowed-positions"
    else if own.name == "$crate" then some "paths.qualifiers.macro-crate.allowed-positions"
    /- "`self` may only be used as the first segment of a path (without a preceding `::`) or as the last segment (preceded by `::`)." (paths.qualifiers.mod-self.restriction) -/
    else if own.isWord "self" then some "paths.qualifiers.mod-self.restriction"
    else none

mutual
/-- "Braces can be nested, creating a tree of paths, where each grouping of segments is logically combined with its parent to create a full path." (items.use.multiple-syntax.intro) -/
def useLeaves (before : Path) : Node → List UseLeaf
  | .node .UseTree parts =>
    let own := match parts.find? (isA .SimplePath) with
      | some path => pathOf path
      | none => { names := [] }
    let isGlobal := before.isGlobal || own.isGlobal || (before.names.isEmpty && own.names.isEmpty && hasSign "::" (.node .UseTree parts))
    let path : Path := { isGlobal, names := before.names ++ own.names }
    let place := offsetOf (.node .UseTree parts)
    if hasSign "*" (.node .UseTree parts) then [.glob path place]
    else if hasSign "{" (.node .UseTree parts) then (if parts.any (isA .UseTree) then useLeavesOf path parts else [.nothing path place])
    else
      let rename := if hasSign "as" (.node .UseTree parts) then parts.getLast?.bind fun last => (wordOf? last).map fun word => if word.hasText "_" then none else word.ident?.map (·.name) else none
      /- "A path of the form `P::self` is equivalent to `P::{self}`" (items.use.self.trailing) -/
      let isSelf := path.names.length > 1 && (path.names.getLast?).any (·.isWord "self")
      let path := if isSelf then { path with names := path.names.dropLast } else path
      match if before.names.isEmpty && path.isGlobal && (path.names.map (·.name)) == ["self"] then none else misplaced? path with
      | some rule => [.wrong rule place]
      | none => match rename with
        | some name => [.one path name isSelf place]
        | none => match needsName? path with
          | some rule => [.wrong rule place]
          | none => [.one path (path.names.getLast?.map (·.name)) isSelf place]
  | .node _ parts => useLeavesOf before parts
  | .leaf _ => []

def useLeavesOf (before : Path) : List Node → List UseLeaf
  | [] => []
  | part :: parts => (if isA .UseTree part then useLeaves before part else []) ++ useLeavesOf before parts
end

/-- Who may use an item, by its `Visibility` (vis.scoped). -/
def visOf (module : ModId) (scope : ScopeId) (tree : Option Node) : M Vis := do
  let here := (← get).realModule module
  match tree with
  | none => return .within here
  | some tree =>
    let tree := match tree with
      | .node _ [.leaf (.fragment _ inside)] => inside
      | own => own
    if !hasSign "pub" tree then return .within here
    if let some path := part? .SimplePath tree then
      let names := pathOf path
      let world ← get
      /- "Starting with the 2018 edition, paths for `pub(in path)` must start with `crate`, `self`, or `super`." (vis.scoped.edition2018) -/
      let leads := !names.isGlobal && (names.names.head?).any fun own => own.isWord "crate" || own.isWord "self" || own.isWord "super" || own.name == "$crate"
      if !leads && (world.crateAt module).edition.isFrom .e2018 then refuse "vis.scoped.edition2018" (offsetOf tree)
      match world.followPath module scope names .type !leads with
      | .yes ({ res := .module id, .. }, [], _) =>
        /- "`path` must be a simple path which resolves to an ancestor module of the item whose visibility is being declared." (vis.scoped.in) -/
        if world.isVisible (.within id) here then return .within id
        refuse "vis.scoped.in" (offsetOf tree)
      | _ => refuse "vis.scoped.in" (offsetOf tree)
    if hasSign "crate" tree then return .within (← rootOf module)
    if hasSign "self" tree then return .within here
    if hasSign "super" tree then
      match ((← get).modules[here]!).parent with
      | some around => return .within ((← get).realModule around)
      | none => refuse "paths.qualifiers.super.intro" (offsetOf tree)
    return .everyone

def hasAttribute (name : String) (all : List Attribute) : Bool := all.any (·.is name)

/-- The paths of a `derive`, which "uses the MetaListPaths syntax" (attributes.derive.syntax), each with whether the implementations are to be constant ones, as `derive_const` of the library
has it. -/
def derivesOf (grammar : Ready.Grammar) (all : List Attribute) : Checked (List (Path × Nat)) := do
  let lists ← all.mapM fun own =>
    if own.is "derive" || own.is "derive_const" then
      match read grammar .MetaListPaths (own.words grammar).toArray with
      | .ok tree =>
        let paths := (partsNamed .SimplePath tree).map pathOf
        if paths.any (·.names.any (·.isWord "Self")) then .refuse "paths.simple.syntax" ⟨0, own.offset⟩ else .ok (paths.map (·, own.offset))
      | .error _ => .refuse "attributes.derive.syntax" ⟨0, own.offset⟩
    else .ok []
  return lists.flatten

/-- Whether a tuple struct, a unit struct or such a variant: one that has a constructor of the same name. -/
def hasConstructor (tree : Node) : Bool :=
  match tree with
  | .node .StructStruct _ => hasSign ";" tree
  | .node .TupleStruct _ => true
  | .node .EnumVariant _ => (part? .EnumVariantStruct tree).isNone
  | _ => false

/-- The place of the file of a module without a body: "Ancestor module path components are directories, and the module's contents are in a file with the name of the module plus the `.rs` extension"
(items.mod.outlined.search), or "the name of the module as a directory with the contents in a file named `mod.rs` within that directory" (items.mod.outlined.search-mod). Gives the file, and the
directory for its own modules. -/
def fileOfModule (world : World) (around : Module) (name : String) (attributes : List Attribute) : Except String (String × String) :=
  let join (directory file : String) := if directory.isEmpty then file else directory ++ "/" ++ file
  match attributes.findSome? fun own => if own.is "path" then own.text? else none with
  | some path =>
    /- "For `path` attributes on modules not inside inline module blocks, the file path is relative to the directory the source file is located." Inside of them it's relative to "the directory of
    the mod-rs file including the inline module components as directories" (items.mod.outlined.path). -/
    let file := clean (join (if around.isInline then around.directory else around.fileDirectory) path)
    .ok (file, directoryOf file)
  | none =>
    let one := join around.directory (name ++ ".rs")
    let other := join around.directory (name ++ "/mod.rs")
    match world.files.contains one, world.files.contains other with
    | true, false => .ok (one, join around.directory name)
    | false, true => .ok (other, join around.directory name)
    | true, true => .error "items.mod.outlined.search-mod"
    | false, false => .error "items.mod.outlined.search"
where
  directoryOf (path : String) : String := "/".intercalate (path.splitOn "/").dropLast
  clean (path : String) : String :=
    "/".intercalate ((path.splitOn "/").foldl (fun done part => if part == ".." && !done.isEmpty then done.dropLast else if part == "." then done else done ++ [part]) [])

/-- The path of a file that a program names, from the one where it does so: "The file is located relative to the current file" (core::include_str). -/
def besideFile (file path : String) : String :=
  let directory := fileOfModule.directoryOf file
  fileOfModule.clean (if directory.isEmpty then path else directory ++ "/" ++ path)

/-- How a macro is expanded: by what the compiler has inside, if its attribute says so. -/
def builtinOr (attributes : List Attribute) (name : String) (body : MacroBody) : MacroBody :=
  match attributes.find? (·.is "rustc_builtin_macro") with
  | some { input := .list (word :: _), .. } => .builtin ((word.ident?.map (·.name)).getD name)
  | some _ => .builtin name
  | none => body

/-- The path of an invocation, and the words between its brackets: "A declarative macro is invoked using a macro invocation" (macros.fls_3jspk8obv7sd/1), and "A function-like macro is invoked using a macro invocation"
(macros.fls_lfmb22bfnrye/1). -/
def invocationOf (own : Node) : Path × List Word :=
  let path := ((part? .SimplePath own).map pathOf).getD { names := [] }
  match part? .DelimTokenTree own with
  | some tokens => (path, insideBrackets tokens)
  | none =>
    /- `MacroInvocationSemi` has its brackets itself. -/
    let inside := ((partsOf own).dropWhile fun part => !(wordOf? part).any fun word => ["(", "[", "{"].any word.hasText)
    let inside := if (own.leaves.getLast?).any (·.hasText ";") then inside.dropLast else inside
    (path, leaves ((inside.drop 1).dropLast))

/-- Put an invocation aside until its macro can be found. What it expands to may define macros for what comes behind it, so the scope goes on through its slot. -/
def invoke (module : ModId) (place : Place') (scope : ScopeId) (own : Node) : M ScopeId := do
  let (path, words) := invocationOf own
  let slot ← newSlot
  modify fun world => { world with pending := world.pending.push { module, scope, slot, path, words, place, offset := offsetOf own, expansion := world.inside } }
  newScope (.expansion slot scope)

/-- "When `macro_rules!` is used to define a macro, the macro enters the scope after the definition (note that it can still be used recursively, since names are looked up from the invocation site), up until its
surrounding scope, typically a module, is closed." (macro.decl.scope.textual.intro) "By default, a macro has no path-based scope." (macro.decl.scope.path-based.intro) It gets one by `macro_export`
(macro.decl.scope.path-based.intro/4), which "exports the macro from the crate and makes it available in the root of the crate for path-based resolution" (macro.decl.scope.macro_export.intro), and by which it
is "exported from the crate root so that it can be referred to in other crates by path" (macro.decl.scope.macro_export.export). -/
def defineMacro (module : ModId) (scope : ScopeId) (attributes : List Attribute) (own : Node) : M ScopeId := do
  let number ← crateOf module
  let crate := (← get).crates[number]!
  let definition ← ofChecked (Macro.define crate.edition crate.isLibrary number own)
  /- "Only the first use of `macro_export` on a macro has effect." (macro.decl.scope.macro_export.duplicates) "With the MetaListIdents syntax, it accepts a single `local_inner_macros` value."
  (macro.decl.scope.macro_export.syntax) -/
  let export' := attributes.find? (·.is "macro_export")
  let hasLocalInner := match export' with
    | some { input := .list words, .. } => words.any (·.hasText "local_inner_macros")
    | _ => false
  let body := builtinOr attributes definition.name (.rules definition)
  let id ← newMacro { name := definition.name, body, crate := number, module, scope, hasLocalInner, isExported := export'.isSome, offset := offsetOf own }
  /- "By default, macros only have textual scope and cannot be resolved by path. When the `macro_export` attribute is used, the macro is made available in the crate root and can be referred to by its path."
  (macro.decl.scope.macro_export.path-based) -/
  if export'.isSome then addEntry crate.root definition.name .macro (.macro id) .everyone (offsetOf own)
  newScope (.macro id scope)

/-- "The implicitly defined same-named constant of a unit-like struct, or the same-named constructor function of a tuple struct, has a visibility no greater than `pub(crate)`" with
`non_exhaustive` (attributes.type-system.non_exhaustive.construction), and none that is greater than one of its fields has. -/
def constructorVis (module : ModId) (scope : ScopeId) (attributes : List Attribute) (vis : Vis) (tree : Node) : M Vis := do
  let mut all := vis
  if hasAttribute "non_exhaustive" attributes then all := (← get).narrower all (.within (← rootOf module))
  for field in ((part? .TupleFields tree).map (partsNamed .TupleField)).getD [] do
    all := (← get).narrower all (← visOf module scope (part? .Visibility field))
  return all

/-- What is associated with a trait or an implementation. -/
def associate (module : ModId) (scope : ScopeId) (owner : ItemId) (attributes : List Attribute) (vis : Vis) (tree : Node) : M Unit := do
  let name := (ident? tree).getD { name := "_", offset := offsetOf tree }
  let (kind, space) := match tree with
    | .node .Function _ => (Kind.function, Space.value)
    | .node .ConstantItem _ => (Kind.const, Space.value)
    | _ => (Kind.typeAlias, Space.type)
  let own := (← get).items[owner]!
  /- "Associated items in a `pub` Trait are public by default" (vis.default). -/
  let vis := match own.kind with
    | .trait _ => own.vis
    | _ => vis
  let id ← newItem { kind, name, parent := module, owner := some owner, tree, attributes, vis, scope }
  modify fun world => { world with items := world.items.modify owner fun item => { item with children := item.children.push id } }
  if let .trait inside := own.kind then addEntry inside name.name space (.item id) vis (offsetOf tree)

/-- "Identifiers are restricted to the ASCII subset of `XID_Start` and `XID_Continue` in the following situations" (ident.ascii-limitations, lexical-elements.fls_irwcldiotei2): in these. -/
def isAscii (name : String) : Bool := name.toList.all fun c => decide (c.toNat < 128)

/-- What stands in an external block. -/
def collectForeign (module : ModId) (scope : ScopeId) (attributes block : List Attribute) (vis : Vis) (tree : Node) : M Unit := do
  let name := (ident? tree).getD { name := "_", offset := offsetOf tree }
  let (kind, space) := match tree with
    | .node .Function _ => (Kind.function, Space.value)
    | .node .StaticItem _ => (Kind.static, Space.value)
    | _ => (Kind.typeAlias, Space.type)
  /- "Item names in external blocks" (ident.ascii-limitations, lexical-elements.fls_op0lp1i065di) -/
  if !isAscii name.name then problem "ident.ascii-limitations" (offsetOf tree)
  let id ← newItem { kind, name, parent := module, tree, attributes, vis, scope, isForeign := true, block }
  addEntry module name.name space (.item id) vis (offsetOf tree)

/-- The macros that a crate exports: those that its root has under `macro_export`. "Macros to be imported with `macro_use` must be exported with `macro_export`" (macro.decl.scope.macro_use.export), and
"`macro_export` allows the use of `macro_use` on an `extern crate` to import the macro into the `macro_use` prelude" (macro.decl.scope.macro_export.macro_use). -/
def exportedMacros (world : World) (root : ModId) : List (String × MacroId) :=
  (world.modules[root]!).entries.fold (fun all name own => match own.ofMacro with
    | some { res := .macro id, vis := .everyone, .. } => (name, id) :: all
    | _ => all) []

/-- Collect what stands in a module, a trait or a block, one after the other, and give the textual scope behind it. -/
abbrev Collect := ModId → Place' → ScopeId → List Node → M ScopeId

/-- What every item has: the module, the scope, its attributes, who may use it, and its tree. -/
structure Found' where
  module : ModId
  scope : ScopeId
  attributes : List Attribute
  vis : Vis
  name : Ident
  tree : Node
  /-- The words of who may use it. -/
  visibility : List Word := []

def Found'.offset (own : Found') : Nat := offsetOf own.tree

/-- Make an item, and put it under its name in these namespaces. "Unlike an associated constant, a free constant may be unnamed by using an underscore instead of the name."
(items.const.unnamed.intro) -/
def Found'.define (own : Found') (kind : Kind) (spaces : List Space) : M ItemId := do
  let id ← newItem { kind, name := own.name, parent := own.module, tree := own.tree, attributes := own.attributes, vis := own.vis, scope := own.scope }
  if own.name.name != "_" then
    for space in spaces do addEntry own.module own.name.name space (.item id) own.vis own.offset
  return id

/-- Put the derive macros of an item aside: "for each element in the list of derives, the corresponding derive macro expands to zero or more items" (attributes.derive.behavior). A procedural one gets "the
token stream of the item to which the `derive` attribute is applied" (macro.proc.derive.output/1), "without the invoking `derive` attribute as well as any preceding `derive` attributes"
(macros.fls_grtiwf7q8jah/1), and as `cfg` leaves it. It gets the helper attributes of the others, too: "While their purpose is to be used by the macro that declared them, they can be seen by any macro"
(macro.proc.derive.attributes.intro/3). "The sole parameter of the macro implementation function captures the token stream produced from the related `EnumDeclaration`, `StructDeclaration`, or
`UnionDeclaration`" (macros.fls_caa16usjxryg/1), which "excludes the contents of the source file of any outline module declared within the related abstract data type" (macros.fls_TFDKS0Nl3Rwh/1). "A derive macro is invoked
using attribute `derive`" (macros.fls_x96a0xzcyrko/1). "These macros are given the token stream of a struct, enum, or union definition and can emit new items after it" (macro.proc.derive.intro/2): "Derive macros are used
to construct new syntax for abstract data types" (macros.fls_e5x92q2rq8a0/2). -/
def Found'.derive (own : Found') (id : ItemId) : M Unit := do
  let grammar ← grammarOfModule own.module
  let crate := (← get).crateAt own.module
  for (one, i) in own.attributes.zipIdx do
    let paths ← ofChecked (derivesOf grammar [one])
    if paths.isEmpty then continue
    let words ← if crate.isLibrary then pure [] else do
      let others := (own.attributes.zipIdx.filter fun (one, j) => !one.isInner && !(one.is "derive" && j ≤ i)).map (·.1)
      let inside ← ofChecked (configured grammar crate.options own.tree)
      pure (others.flatMap (·.wordsInFile grammar) ++ own.visibility ++ inside)
    for (path, offset) in paths do
      let slot ← newSlot
      modify fun world => { world with pending := world.pending.push { module := own.module, scope := own.scope, slot, path, words, place := .derived id, offset, expansion := world.inside } }

/-- The procedural macro that a function defines, if it does: which kind of macro, its name and its helper attributes. "The `proc_macro` attribute defines a function-like procedural macro"
(macro.proc.proc_macro.intro/1), "Applying the `proc_macro_derive` attribute to a function defines a derive macro that can be invoked by the `derive` attribute" (macro.proc.derive.intro/1), and "The
`proc_macro_attribute` attribute defines an attribute macro which can be used as an outer attribute" (macro.proc.attribute.intro/1). "Attribute `proc_macro` turns the related function into a function-like macro", "Attribute
`proc_macro_attribute` turns the related function into an attribute macro" and "Attribute `proc_macro_derive` turns the related function into a derive macro, where `DeriveName` defines the name of the derive macro
available to attribute `derive`" (attributes.fls_t4ez0zg1m569/1, attributes.fls_gc3ly8fsodf1/1, attributes.fls_ir9i4i2x5gyx/1), so its function "shall be subject to" that attribute (macros.fls_ljkjmegynhiy/1,
macros.fls_7gcnui9beky/1, macros.fls_eb8jxl70wmeh/1). "The `HelperAttributeList` declares the derive helper attributes of the derive macro" (attributes.fls_NydVxyb43TH6/1). "The name of the derive macro is given by
DeriveMacroName"
(macro.proc.derive.syntax/5), and "a helper attribute for a derive macro is declared by adding its identifier to the `attributes` list" (macro.proc.derive.attributes.decl/1). -/
def proceduralOf? (grammar : Ready.Grammar) (name : Ident) (attributes : List Attribute) : Option (Macro.Flavor × Ident × List String) :=
  attributes.findSome? fun one =>
    if one.is "proc_macro" then some (.function, name, [])
    else if one.is "proc_macro_attribute" then some (.attribute, name, [])
    else if one.is "proc_macro_derive" then match read grammar .ProcMacroDeriveAttribute (one.words grammar).toArray with
      | .ok tree => ((part? .DeriveMacroName tree).bind ident?).map fun name =>
        (.derive, name, (((part? .DeriveMacroAttributes tree).map (·.leaves)).getD []).filterMap fun (word : Word) => (word.ident?.map (·.name)).filter (· != "attributes"))
      | .error _ => none
    else none

/-- Make the macro that a function defines: "The `proc_macro` attribute publicly defines the macro in the macro namespace in the root of the crate with the same name as the function"
(macro.proc.proc_macro.namespace/1), "The `proc_macro_derive` attribute publicly defines the derive macro in the macro namespace in the root of the crate" (macro.proc.derive.namespace/1), and "The
`proc_macro_attribute` attribute defines the attribute in the macro namespace in the root of the crate with the same name as the function" (macro.proc.attribute.namespace/1). "A macro implementation function enters the
name of the procedural macro into the macro namespace." (macros.fls_mewfehvgm16r/1) So "Function-like procedural macros" and "Attribute macros" are names there (names.namespaces.kinds/30,
names.namespaces.kinds/33). Nobody else sees the
function, for such a crate "must only export procedural macros" (link.proc-macro/2). -/
def collectFunction (own : Found') : M Unit := do
  let world ← get
  let number ← crateOf own.module
  let crate := world.crates[number]!
  let grammar ← grammarOfModule own.module
  match if crate.isProcMacro && own.module == crate.root then proceduralOf? grammar own.name own.attributes else none with
  | none => discard (own.define .function [.value])
  | some (flavor, name, helpers) =>
    let id ← own.define .function []
    addEntry own.module own.name.name .value (.item id) (.within own.module) own.offset
    let made ← newMacro { name := name.name, body := .procedural flavor id helpers, crate := number, module := own.module, scope := own.scope, offset := own.offset }
    if flavor != .function && reservedAttributes.contains name.name then problem "names.resolution.expansion.macros.reserved-names" own.offset
    addEntry crate.root name.name .macro (.macro made) .everyone own.offset

/-- The attributes inside of an item, if it's compiled. -/
def Found'.inner? (own : Found') (tree : Node) : M (Option (List Attribute)) := do
  let grammar ← grammarOfModule own.module
  ofChecked (active grammar (← get).crates[← crateOf own.module]!.options (attributesOf tree))

/-- Whether a module stands in a block, be it in others that stand in it too. -/
def World.isInBlock (world : World) : (most : Nat) → ModId → Bool
  | 0, _ => false
  | most + 1, module =>
    let own := world.modules[module]!
    own.isBlock || (own.isInline && own.parent.any (world.isInBlock most))

/-- "A module item is a module, surrounded in braces, named, and prefixed with the keyword `mod`." "A module without a body is loaded from an external file." (items.mod.def,
items.mod.outlined.intro) The textual scope of macros "can enter child modules and even span across multiple files" (macro.decl.scope.textual.intro). -/
def collectModule (go : Collect) (own : Found') : M ScopeId := do
  let world ← get
  let around := world.modules[own.module]!
  let isInline := hasSign "{" own.tree
  let crate := world.crates[around.crate]!
  let name := own.name.name
  /- "Module names loaded from the filesystem without a `path` attribute" (ident.ascii-limitations, lexical-elements.fls_mt1u4m3simhc) -/
  if !isInline && !isAscii name && !hasAttribute "path" own.attributes then refuse "ident.ascii-limitations" own.offset
  /- "When the module does not have a `path` attribute, the path to the file mirrors the logical module path" (items.mod.outlined.intro/2), and a block has no place in such a path: `rustc` refuses it
  (`docs/open-points.md`). -/
  if !isInline && !hasAttribute "path" own.attributes && world.isInBlock world.modules.size own.module then refuse "items.mod.outlined.intro" own.offset
  let (body, directory, fileDirectory) ← if isInline then
      /- The directory of an inline module is that of its name, or of its `path` (items.mod.outlined.path.search-nested). -/
      let directory := match own.attributes.findSome? fun one => if one.is "path" then one.text? else none with
        | some path => fileOfModule.clean (if around.isInline || around.fileDirectory.isEmpty then around.directory ++ "/" ++ path else around.fileDirectory ++ "/" ++ path)
        | none => if around.directory.isEmpty then name else around.directory ++ "/" ++ name
      pure (partsOf own.tree, directory, around.fileDirectory)
    else match fileOfModule world around name own.attributes with
      | .ok (file, directory) => pure (partsOf (← readSource crate file), directory, fileOfModule.directoryOf file)
      | .error rule => refuse rule own.offset
  let some inner ← own.inner? (.node .Crate (body.filter (isA .InnerAttribute))) | return own.scope
  checkAttributes own.module own.scope .module [] inner
  let all := own.attributes ++ inner
  let hasNoPrelude := around.hasNoPrelude || hasAttribute "no_implicit_prelude" all
  let id ← newModule { crate := around.crate, parent := some own.module, name, directory, fileDirectory, isInline, hasNoPrelude }
  let item ← newItem { kind := .module id, name := own.name, parent := own.module, tree := .node .Module [], attributes := all, vis := own.vis, scope := own.scope }
  modify fun world => { world with modules := world.modules.modify id fun one => { one with item := some item } }
  addEntry own.module name .type (.module id) own.vis own.offset
  let behind ← go id .items own.scope (body.filter (isA .Item))
  /- "When `macro_use` is used on a module, the module's macro scope extends beyond the module's lexical scope." (macro.decl.scope.macro_use.mod-decl) -/
  return if hasAttribute "macro_use" all then behind else own.scope

/-- "An `extern crate` declaration specifies a dependency on an external crate." (items.extern-crate.intro) -/
def collectExternCrate (own : Found') : M Unit := do
  let reference := ((part? .CrateRef own.tree).map namesOfPath).getD []
  let source := (reference.head?.map (·.name)).getD "_"
  /- "`extern crate` declarations (except the AsClause identifier)" (ident.ascii-limitations, lexical-elements.fls_g72rxs2z5960) -/
  if !isAscii source then refuse "ident.ascii-limitations" own.offset
  let binding := match part? .AsClause own.tree with
    | some clause => ((ident? clause).map (·.name)).getD "_"
    | none => source
  let world ← get
  let number := world.modules[own.module]!.crate
  let crate := world.crates[number]!
  /- "The `self` crate may be imported which creates a binding to the current crate." (items.extern-crate.self) -/
  let root := if source == "self" then some crate.root else (world.crates.find? (·.name == source)).map (·.root)
  if source == "std" then modify fun world => { world with crates := world.crates.modify number fun one => { one with hasStd := true } }
  match root with
  | none => refuse "items.extern-crate.lookup" own.offset
  | some root =>
    if binding != "_" then
      addEntry own.module binding .type (.module root) own.vis own.offset
      /- "If the `extern crate` appears in the crate root, then the crate name is also added to the extern prelude" (items.extern-crate.extern-prelude). -/
      if own.module == crate.root then
        modify fun world => { world with crates := world.crates.modify number fun one => { one with externs := (binding, root, own.vis) :: one.externs } }
    /- "When using the MetaWord syntax, all exported macros are imported. When using the MetaListIdents syntax, only the specified macros are imported." (macro.decl.scope.macro_use.prelude) "The `macro_use`
    attribute may be used any number of times on a form. Multiple instances of `macro_use` in the MetaListIdents syntax may be specified. The union of all specified macros will be imported."
    (macro.decl.scope.macro_use.duplicates) "Macros imported this way are imported into the `macro_use` prelude, not textually, which means that they can be shadowed by any other name. Macros imported by
    `macro_use` can be used before the import statement." (macro.decl.scope.macro_use.prelude) "`rustc` currently prefers the last macro imported in case of conflict" (macro.decl.scope.macro_use.prelude), and
    so it's here: that one comes first in the list. -/
    for use' in own.attributes.filter (·.is "macro_use") do
      /- "The `macro_use` attribute may not be used on `extern crate self`." (macro.decl.scope.macro_use.extern-crate-self) -/
      if source == "self" then problem "macro.decl.scope.macro_use.extern-crate-self" own.offset
      /- "Specifying `macro_use` on an `extern crate` declaration in the crate root" (macro.decl.scope.macro_use.prelude): anywhere else it's an error. -/
      if own.module != crate.root then problem "macro.decl.scope.macro_use.prelude" own.offset
      let all := exportedMacros (← get) root
      let wanted : Option (List Ident) := match use'.input with
        | .list words => some (words.filterMap Word.ident?)
        | _ => none
      /- "Macros to be imported with `macro_use` must be exported with `macro_export`." (macro.decl.scope.macro_use.export) -/
      for name in wanted.getD [] do
        if (all.lookup name.name).isNone then problem "macro.decl.scope.macro_use.export" name.offset
      let exported := all.filter fun (name, _) => wanted.all fun these => these.any (·.name == name)
      modify fun world => { world with crates := world.crates.modify number fun one => { one with macroUse := exported ++ one.macroUse } }

/-- "A use declaration creates one or more local name bindings synonymous with some other path." (items.use.intro) -/
def collectUse (own : Found') : M Unit := do
  let isOld := !((← get).crateAt own.module).edition.isFrom .e2018
  for leaf in useLeavesOf { names := [] } (partsOf own.tree) do
    match leaf with
    | .wrong rule offset => problem rule offset
    | .one path name isSelf offset =>
      /- "Starting with the 2018 edition the `::` prefix refers to the extern prelude, which cannot be directly imported." (items.use.restrictions.extern-prelude) -/
      let isRoot := path.isGlobal && (path.names.map (·.name)) == ["self"]
      if isRoot && !isOld then problem "items.use.restrictions.extern-prelude" offset
      else
        let path := if isRoot then { names := [{ name := "crate" }] } else path
        /- "Items can be imported without binding to a name by using an underscore". Each gets a name that nobody can write, so that many may stand in one module, and glob imports take them, too
        (items.use.as-underscore). -/
        let name := name.getD s!"_ {(← get).imports.size}"
        newImport { module := own.module, path, name, vis := own.vis, isSelf, mark := ((path.names.getLast?).map (·.mark)).getD 0, scope := own.scope, offset }
    | .glob path offset =>
      /- "In the 2015 edition, paths are relative to the crate root, so an import such as `use *;` is valid, and it means to import everything from the crate root." (items.use.glob.edition2018) -/
      if path.names.isEmpty && !isOld then problem "items.use.glob.edition2018" offset
      else newGlob { module := own.module, path, vis := own.vis, scope := own.scope, offset, isPrelude := hasAttribute "prelude_import" own.attributes }
    | .nothing path offset => if !path.names.isEmpty then newGlob { module := own.module, path, vis := own.vis, scope := own.scope, offset, isEmpty := true }

/-- A `macro` of the library, which has path-based scope like any item. -/
def collectMacro (own : Found') : M Unit := do
  let number ← crateOf own.module
  let crate := (← get).crates[number]!
  let rules := Macro.rulesOfMacro crate.edition own.tree
  if let some (rule, place) := Macro.wrongRule? rules then refuse rule place
  let name := own.name.name
  let body := builtinOr own.attributes name (.rules { name, rules, edition := crate.edition, crate := number })
  let id ← newMacro { name, body, crate := number, module := own.module, scope := own.scope, isOpaque := !hasAttribute "rustc_macro_transparency" own.attributes, offset := own.offset }
  addEntry own.module name .macro (.macro id) own.vis own.offset

/-- A struct "defines … in the type namespace of the module or block where it is located", and one like a tuple or without fields has a constructor in the value namespace (items.struct). -/
def collectStruct (own : Found') : M Unit := do
  let name := (ident? own.tree).getD own.name
  let own := { own with name }
  let id ← own.define .struct [.type]
  if hasConstructor own.tree then
    addEntry own.module name.name .value (.ctor id) (← constructorVis own.module own.scope own.attributes own.vis own.tree) own.offset
  own.derive id

/-- "Enum variants … are also public by default" in a public enum (vis.default). -/
def collectEnum (own : Found') : M Unit := do
  let around := (← get).modules[own.module]!
  let inside ← newModule { crate := around.crate, parent := some own.module, name := own.name.name }
  let id ← own.define (.enum inside) [.type]
  for variant in ((part? .EnumVariants own.tree).map (partsNamed .EnumVariant)).getD [] do
    if let some attributes ← own.inner? variant then
      checkAttributes own.module own.scope .variant own.attributes attributes
      let name := (ident? variant).getD { name := "_" }
      let one ← newItem { kind := .variant, name, parent := inside, owner := some id, tree := variant, attributes, vis := own.vis, scope := own.scope }
      modify fun world => { world with items := world.items.modify id fun item => { item with children := item.children.push one } }
      addEntry inside name.name .type (.item one) own.vis (offsetOf variant)
      addEntry inside name.name .value (.ctor one) (← constructorVis own.module own.scope attributes own.vis variant) (offsetOf variant)
  own.derive id

def collectTrait (go : Collect) (own : Found') : M Unit := do
  let around := (← get).modules[own.module]!
  let some inner ← own.inner? own.tree | return
  checkAttributes own.module own.scope .trait [] inner
  let inside ← newModule { crate := around.crate, parent := some own.module, name := own.name.name, isTrait := true }
  let id ← own.define (.trait inside) [.type]
  discard (go own.module (.associated id) own.scope (partsNamed .AssociatedItem own.tree))

def collectImplementation (go : Collect) (own : Found') : M Unit := do
  let some inner ← own.inner? own.tree | return
  checkAttributes own.module own.scope (if isA .TraitImpl own.tree then .traitImpl else .inherentImpl) [] inner
  let own := { own with name := { name := "_", offset := own.offset }, attributes := own.attributes ++ inner }
  let id ← own.define .impl []
  modify fun world => { world with implementations := world.implementations.push id }
  discard (go own.module (.associated id) own.scope (partsNamed .AssociatedItem own.tree))

def collectExternBlock (go : Collect) (own : Found') : M Unit := do
  let some inner ← own.inner? own.tree | return
  checkAttributes own.module own.scope .externBlock [] inner
  let crate := (← get).crateAt own.module
  let isUnsafe := hasSign "unsafe" own.tree
  if !crate.isLibrary then
    /- "Starting with the 2024 Edition, the `unsafe` keyword is required semantically." (items.extern.unsafe-required) -/
    if !isUnsafe && ((← get).editionOf ((own.tree.leaves.head?.map Word.mark).getD 0) own.module).isFrom .e2024 then problem "items.extern.unsafe-required" own.offset
    if let some rule := ((part? .Abi own.tree).bind fun abi => (abi.leaves.head?).bind stringOf?).bind wrongAbi? then problem rule own.offset
  /- What the items of the block have to know of it goes with their attributes. -/
  let abi := (part? .Abi own.tree).map fun abi => ({ path := [{ name := "abi" }], input := .list abi.leaves } : Attribute)
  let safety : List Attribute := if isUnsafe then [{ path := [{ name := "unsafe block" }] }] else []
  discard (go own.module (.foreign (abi.toList ++ safety ++ own.attributes ++ inner)) own.scope (partsNamed .ExternalItem own.tree))

/-- An item that a module can have. -/
def collectItem (go : Collect) (own : Found') : M ScopeId := do
  match own.tree with
  | .node .Module _ => return ← collectModule go own
  | .node .ExternCrate _ => collectExternCrate own
  | .node .UseDeclaration _ => collectUse own
  | .node .MacroDefinition _ => collectMacro own
  | .node .Function _ => collectFunction own
  | .node .ConstantItem _ => discard (own.define .const [.value])
  | .node .StaticItem _ => discard (own.define .static [.value])
  | .node .TypeAlias _ => discard (own.define .typeAlias [.type])
  | .node .TraitAlias _ => discard (own.define .traitAlias [.type])
  | .node .Union _ => own.derive (← own.define .union [.type])
  | .node .Struct [tree] => collectStruct { own with tree }
  | .node .Enumeration _ => collectEnum own
  | .node .Trait _ => collectTrait go own
  | .node .Implementation [tree] => collectImplementation go { own with tree }
  | .node .ExternBlock _ => collectExternBlock go own
  | _ => problem "items.syntax" own.offset
  return own.scope

/-- Whether the path of an attribute has `Self` in it, which no SimplePath has (paths.simple.syntax). -/
def Attribute.hasSelf (own : Attribute) : Bool := !own.isFound && own.path.any (·.isWord "Self")

/-- Whether an attribute can be a macro: its name is none of the language's other ones, and its path doesn't begin with a tool. -/
def Attribute.isOpen (own : Attribute) : Bool :=
  !own.isFound && !own.isHelper && (own.isGlobal || match own.path with
    | [name] => !attributeNames.contains name.name || attributeMacros.contains name.name
    | first :: _ => !tools.contains first.name
    | [] => false)

/-- An item itself, without its attributes and who may use it. -/
def formOf (tree : Node) : Node :=
  match (partsOf tree).filter fun part => !isA .OuterAttribute part with
  | [.node .VisItem parts] => parts.getLastD tree
  | [.node .MacroItem [own]] => own
  | plain => plain.getLastD tree

/-- The attributes inside of a function's body, which are the function's: "inner attributes are allowed directly after the `{` inside its body block" (items.fn.attributes.intro). -/
def attributesInBody (form : Node) : List Attribute :=
  match form with
  | .node .Function parts => match parts.getLast? with
    | some (.leaf (.fragment .BlockExpression inside)) => (attributesOf inside).filter (·.isInner)
    | some block => if isA .BlockExpression block then (attributesOf block).filter (·.isInner) else []
    | none => []
  | _ => []

/-- Collect an item, or what is associated with one, with the attributes that are left of it, and give the textual scope behind it. -/
def collectWith (go : Collect) (module : ModId) (place : Place') (scope : ScopeId) (tree : Node) (attributes : List Attribute) : M ScopeId := do
  let grammar ← grammarOfModule module
  let crate := (← get).crates[← crateOf module]!
  let target := targetOf (← get) place (formOf tree)
  /- "The helper attributes introduced by that derive macro become in scope 1) for attributes that are applied to that item and are applied lexically after the derive macro invocation"
  (macro.proc.derive.attributes.scope/1): "The scope extends from just after the `derive` attribute to the end of the item" (names.scopes.derive.scope/2), and these come first, for "Helper attributes shadow other attributes
  of the same name in scope" (names.scopes.derive.shadow/1) and "Derive helpers" are the first scope of all (names.resolution.expansion.macros.visitation-order/3). Each attribute is looked at with those of the derives in
  front of it. -/
  let inScope (world : World) (grammar : Ready.Grammar) (all : List Attribute) : List Attribute × List String :=
    all.foldl (fun (done, helpers) one =>
      let isHelper := one.isHelper || match one.path, one.isGlobal with
        | [name], false => helpers.contains name.name && !one.isFound
        | _, _ => false
      (done ++ [{ one with isHelper }], if one.isFound && one.is "derive" then helpers ++ (helpersOf world grammar module scope [one]).filter (· != "default") else helpers)) ([], [])
  if !crate.isLibrary then
    if let some own := attributes.find? Attribute.hasSelf then refuse "paths.simple.syntax" own.offset
  /- What a test harness has is not compiled without it (cfg.test, attributes.testing.test). -/
  if crate.isLibrary then
    if ["test", "bench", "test_case"].any (hasAttribute · attributes) then return scope
  else
    /- The macros among the attributes are taken in their order, and nobody looks at what stands behind `test`. -/
    let world ← get
    let attributes := (inScope world grammar attributes).1
    let before := attributes.takeWhile fun one => !(one.isFound && one.is "test")
    if let some number := before.findIdx? fun one => one.isOpen && !(one.path.length == 1 && (one.path.head?).any fun name => world.isOfLibrary name.mark && !attributeMacros.contains name.name) then
      let own := attributes[number]!
      let slot ← newSlot
      let path : Path := { isGlobal := own.isGlobal, names := own.path }
      modify fun world => { world with pending := world.pending.push { module, scope, slot, path, place := .attributed place tree attributes number, offset := own.offset, expansion := world.inside } }
      return ← newScope (.expansion slot scope)
    let testing := (attributes.drop before.length).take 1
    checkAttributes module scope target [] (if testing.isEmpty || target == .macroCall then attributes else testing)
    if !testing.isEmpty && target != .macroCall then return scope
  let tree ← ofChecked (pruned grammar crate.options tree)
  if !crate.isLibrary then
    if let some (rule, place) := withoutProduction? tree then refuse rule place
    let wrong := wrongIn tree
    if let some (rule, place) := wrong.find? (·.1 == "paths.simple.syntax") then refuse rule place
    modify fun world => world.complain wrong
  let plain := (partsOf tree).filter fun part => !isA .OuterAttribute part
  match plain with
  | [.node .VisItem parts] =>
    let item := parts.getLastD tree
    /- Both grammars read a visibility in front of these, which have no name that it could be about (`docs/spec-issues/rust-visibility-in-front-of-implementations.md`). -/
    if !crate.isLibrary && isNonempty (part? .Visibility (.node .VisItem parts)) then
      if isA .Implementation item then problem "items.impl.syntax" (offsetOf tree)
      if isA .ExternBlock item then problem "items.extern.syntax" (offsetOf tree)
    let vis ← visOf module scope (part? .Visibility (.node .VisItem parts))
    let visibility := ((part? .Visibility (.node .VisItem parts)).map (·.leaves)).getD []
    collectItem go { module, scope, attributes, vis, name := (ident? item).getD { name := "_", offset := offsetOf item }, tree := item, visibility }
  | [.node .MacroItem [own]] => if isA .MacroRulesDefinition own then defineMacro module scope attributes own else invoke module place scope own
  | [.node .MacroInvocationSemi parts] => invoke module place scope (.node .MacroInvocationSemi parts)
  | _ =>
    /- An `AssociatedItem` or an `ExternalItem`. -/
    let own := plain.getLastD tree
    let vis ← visOf module scope (part? .Visibility tree)
    if let .associated owner := place then
      let isOfTrait := match (← get).items[owner]! with
        | { kind := .trait _, .. } => true
        | { kind := .impl, tree := .node .TraitImpl _, .. } => true
        | _ => false
      /- "Trait items syntactically allow a Visibility annotation, but this is rejected when the trait is validated." (items.traits.associated-visibility) -/
      if !crate.isLibrary && isOfTrait && isNonempty (part? .Visibility tree) then problem "items.traits.associated-visibility" (offsetOf tree)
    let isDefault := ((part? .Defaultness tree).map (hasSign "default")).getD false
    let attributes := if isDefault then { path := [{ name := "default" }] } :: attributes else attributes
    match place with
    | .associated owner => associate module scope owner attributes vis own
    | .foreign block => collectForeign module scope attributes block vis own
    | _ => pure ()
    return scope

/-- Collect an item, or what is associated with one, if it's compiled. -/
def collectOne (go : Collect) (module : ModId) (place : Place') (scope : ScopeId) (tree : Node) : M ScopeId := do
  let grammar ← grammarOfModule module
  let crate := (← get).crates[← crateOf module]!
  let some attributes ← ofChecked (active grammar crate.options (attributesOf tree ++ attributesInBody (formOf tree))) | return scope
  collectWith go module place scope tree attributes

/-- Whether what stands at a place is in a trait. -/
def World.isTrait (world : World) : Place' → Bool
  | .associated owner => ((world.items[owner]!).kind matches .trait _)
  | _ => false

/-- What a macro has matched as an item, as it stands in a trait, an implementation or an external block. What is wrong there as soon as it's read couldn't be seen when it was matched. -/
def matchedItem (module : ModId) (place : Place') (n : Name) (inside : Node) : M Node := do
  let world ← get
  match if n == .Item then none else itemAs? n inside with
  | none => return inside
  | some own =>
    if (world.crateAt module).isLibrary then return own
    match wrongAsReadAt? (world.editionOf · module) (world.isTrait place) own with
    | some (rule, offset) => refuse rule offset
    | none => return own

/-- Collect one after the other. What a macro has matched as an item stands there as a whole. -/
def collectAll : (most : Nat) → Collect
  | 0, _, _, _, trees => refuse "attributes.limits.recursion_limit.intro" ((trees.head?.map offsetOf).getD 0)
  | most + 1, module, place, scope, trees => trees.foldlM (fun scope tree =>
    match tree with
    | .node n [.leaf (.fragment _ inside)] => do collectAll most module place scope [← matchedItem module place n inside]
    | _ => collectOne (collectAll most) module place scope tree) scope

end Rust.Names
