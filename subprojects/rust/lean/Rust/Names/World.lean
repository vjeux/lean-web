import Rust.Names.Attribute

/-!
# The crates of a program, as they are found (names, items)

"A crate contains a tree of nested module scopes. The top level of this tree is a module that is anonymous" (crate.module). What is found while names are resolved and macros are expanded is
kept here: modules with their names, items, macros, imports, and where each piece of text comes from.
-/

namespace Rust.Names

open Grammar Grammar.Reference Lexer Syntax

instance : Inhabited Node := ⟨.leaf default⟩

abbrev ModId := Nat
abbrev ItemId := Nat
abbrev MacroId := Nat
abbrev ScopeId := Nat

/-- The namespaces of items (names.namespaces.kinds). Lifetimes and labels have their own, which live in the scopes of a body. -/
inductive Space where
  | type
  | value
  | macro
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Who may use something (vis). "By default, everything is private" (vis.default), which is the module that it's in. -/
inductive Vis where
  | everyone
  /-- "Makes an item visible within the provided `path`" (vis.scoped.in): a module, and all that is inside of it. -/
  | within (module : ModId)
  deriving DecidableEq, Repr, Inhabited

/-- What a name refers to. -/
inductive Res where
  | module (id : ModId)
  /-- A struct, an enum, a union, a trait, an alias, a function, a constant, a static, or what is associated with a type or a trait. -/
  | item (id : ItemId)
  /-- The constructor of a struct or a variant like a tuple or without fields, by the struct or the variant. -/
  | ctor (id : ItemId)
  /-- A type of the language prelude (names.preludes.lang). -/
  | primitive (name : String)
  | macro (id : MacroId)
  /-- "The tool prelude includes tool names for external tools in the type namespace." (names.preludes.tool) -/
  | tool (name : String)
  /-- "Built-in attributes" are in the macro namespace (names.preludes.lang.entities). -/
  | attribute (name : String)
  deriving DecidableEq, Repr, Inhabited

inductive Kind where
  | module (id : ModId)
  | externCrate
  | function
  | const
  | static
  | struct
  | union
  /-- With the module that has its variants, so that a path can lead through it. -/
  | enum (inside : ModId)
  | variant
  | trait (inside : ModId)
  | traitAlias
  | typeAlias
  | impl
  | globalAsm
  /-- The length of an array or a generic argument that is an expression. -/
  | anonymous
  deriving DecidableEq, Repr, Inhabited

structure Item where
  kind : Kind
  name : Ident
  /-- The module or block that it stands in. -/
  parent : ModId
  /-- The implementation, the trait or the enum that it belongs to. -/
  owner : Option ItemId := none
  /-- Its own production: `Function`, `StructStruct`, `EnumVariant`. -/
  tree : Node
  /-- After `cfg` and `cfg_attr`. -/
  attributes : List Attribute := []
  vis : Vis
  /-- The macros that are in textual scope where it stands. -/
  scope : ScopeId := 0
  /-- Whether it stands in an external block, and the attributes of that, among which `abi` and `unsafe block` say by names of ours what stands in front of it. -/
  isForeign : Bool := false
  block : List Attribute := []
  /-- What is associated with it, and the variants of an enum, in their order. -/
  children : Array ItemId := #[]
  deriving Inhabited

/-- What a name of a module refers to in one namespace, and who may use it. -/
structure Binding where
  res : Res
  vis : Vis
  /-- The glob import that it came by, if it came by one. "Items and named imports are allowed to shadow names from glob imports in the same namespace." (items.use.glob.shadowing) -/
  glob : Option Nat := none
  /-- Whether glob imports give this name to several things: "Glob imports are allowed to import conflicting names in the same namespace as long as the name is not used."
  (names.resolution.expansion.imports.ambiguity.glob-vs-glob) -/
  isAmbiguous : Bool := false
  /-- The import that it came by, if it came by one that names it. -/
  use : Option Nat := none
  /-- The expansion that has written what binds it: none for what stands in a file. -/
  expansion : Nat := 0
  offset : Nat := 0
  deriving Inhabited, Repr

/-- What a module has under one name. -/
structure Names where
  ofType : Option Binding := none
  ofValue : Option Binding := none
  ofMacro : Option Binding := none
  /-- How many imports would bind this name and haven't found yet what they import. -/
  waiting : Nat := 0
  deriving Inhabited

def Names.in (own : Names) : Space → Option Binding
  | .type => own.ofType
  | .value => own.ofValue
  | .macro => own.ofMacro

def Names.with (own : Names) (space : Space) (binding : Binding) : Names :=
  match space with
  | .type => { own with ofType := some binding }
  | .value => { own with ofValue := some binding }
  | .macro => { own with ofMacro := some binding }

/-- "A use declaration creates one or more local name bindings synonymous with some other path." (items.use.intro) -/
structure Import where
  module : ModId
  path : Path
  name : String
  vis : Vis
  /-- "`self` only creates a binding from the type namespace of the parent entity." (items.use.self.namespace) -/
  isSelf : Bool := false
  /-- The expansion that the name is from. -/
  mark : Nat := 0
  scope : ScopeId := 0
  expansion : Nat := 0
  offset : Nat := 0
  deriving Inhabited

/-- `use a::b::*;`, and `use a::b::{};`, which "does not import anything, though the leading path is validated that it is accessible" (items.use.multiple-syntax.empty). -/
structure Glob where
  module : ModId
  path : Path
  vis : Vis
  isEmpty : Bool := false
  scope : ScopeId := 0
  expansion : Nat := 0
  offset : Nat := 0
  /-- Whether it says which module is the prelude, as the library does of its own. -/
  isPrelude : Bool := false
  deriving Inhabited

structure Module where
  crate : Nat
  parent : Option ModId
  name : String
  item : Option ItemId := none
  /-- Whether it's the anonymous scope of a block: what isn't found in it is looked for around it. -/
  isBlock : Bool := false
  /-- The variables of the function around a block, and its generic parameters: its items can't name them. -/
  hiddenVariables : List String := []
  hiddenParameters : List String := []
  /-- Whether its names are the items of a trait, which no `use` can import (items.use.path.disallowed). -/
  isTrait : Bool := false
  entries : Std.HashMap String Names := {}
  /-- The glob imports that take its names, and the imports that take one of them, by that name. What it gets later goes to them as well. -/
  globImporters : Array Nat := #[]
  importers : Std.HashMap String (List Nat) := {}
  /-- Where the files of its modules are, and where its own file is. -/
  directory : String := ""
  fileDirectory : String := ""
  isInline : Bool := false
  /-- "The `no_implicit_prelude` attribute is used to prevent implicit preludes from being brought into scope" (names.preludes.no_implicit_prelude.intro). -/
  hasNoPrelude : Bool := false
  deriving Inhabited

/-- How a macro is expanded. -/
inductive MacroBody where
  | rules (own : Macro.Definition)
  /-- One that the compiler has inside: `#[rustc_builtin_macro]` in the library's source. -/
  | builtin (name : String)
  /-- "Procedural macros allow creating syntax extensions as execution of a function" (macro.proc.intro/1): which function, and the helper attributes that a derive macro has
  (macro.proc.derive.attributes.decl/1). -/
  | procedural (flavor : Macro.Flavor) (function : ItemId) (helpers : List String)
  deriving Inhabited

structure MacroDef where
  name : String
  body : MacroBody
  crate : Nat
  module : ModId
  scope : ScopeId := 0
  /-- Whether all its names are looked up where it's defined, as those of `macro` are (decl_macro). -/
  isOpaque : Bool := false
  /-- "Adding `local_inner_macros` to the `macro_export` attribute causes all single-segment macro invocations in the macro definition to have an implicit `$crate::` prefix."
  (macro.decl.scope.macro_export.local_inner_macros) -/
  hasLocalInner : Bool := false
  isExported : Bool := false
  expansion : Nat := 0
  offset : Nat := 0
  deriving Inhabited

/-- "Textual scope is based largely on the order that things appear in source files" (macro.decl.scope.textual.intro). -/
inductive TextScope where
  | start
  | macro (id : MacroId) (before : ScopeId)
  /-- What an invocation expands to can define macros for what comes behind it. -/
  | expansion (slot : Nat) (before : ScopeId)
  deriving Inhabited

/-- Where a word comes from that a macro has written. -/
structure Mark where
  /-- What it had in the definition. -/
  before : Nat
  source : MacroId
  expansion : Nat
  deriving Inhabited

structure SourceFile where
  path : String
  start : Nat
  size : Nat
  deriving Inhabited

structure Crate where
  name : String
  root : ModId
  edition : Edition
  isLibrary : Bool := false
  options : List Option' := []
  /-- The crates that a path can begin with: "External crates imported with `extern crate` in the root module or provided to the compiler" (names.preludes.extern.intro). -/
  externs : List (String × ModId × Vis) := []
  /-- "Each crate has a standard library prelude, which consists of the names from a single standard library module." (names.preludes.std.intro) -/
  prelude : Option ModId := none
  /-- The `macro_use` prelude (names.preludes.macro_use.intro): what an `extern crate` of the program has imported. -/
  macroUse : List (String × MacroId) := []
  /-- And what comes into it from `std` or `core` by itself. -/
  macroUseOfStd : List (String × MacroId) := []
  attributes : List Attribute := []
  /-- "The crate type of `proc-macro`" (macro.proc.def/1). -/
  isProcMacro : Bool := false
  /-- Whether `std` is among the crates that it's made of, which has a panic handler. -/
  hasStd : Bool := false
  deriving Inhabited

/-- What an invocation has to be expanded into: "Items including associated items" (macro.invocation.item), or what stands in "External blocks" (macro.invocation.extern). "Macros can expand to expressions,
statements, items (including traits, impls, and foreign items), types, or patterns" (macro.decl.intro): the others are where bodies and types are read. -/
inductive Place' where
  | items
  | associated (owner : ItemId)
  | foreign (attributes : List Attribute)
  /-- A derive macro, with the item that it's applied to. -/
  | derived (item : ItemId)
  /-- An attribute that can be a macro, with what it's on, where that stands, all of its attributes, and the number of this one. -/
  | attributed (place : Place') (tree : Node) (attributes : List Attribute) (number : Nat)
  deriving Inhabited

structure Pending where
  module : ModId
  scope : ScopeId
  slot : Nat
  path : Path
  words : List Word := []
  place : Place' := .items
  offset : Nat := 0
  /-- How many macros have written it, one inside of the other. -/
  depth : Nat := 0
  /-- The expansion that has written it. -/
  expansion : Nat := 0
  deriving Inhabited

/-- A macro that was found for an invocation, which is to be the same when everything is expanded. -/
structure Invocation where
  module : ModId
  scope : ScopeId
  path : Path
  expansion : Nat
  found : MacroId
  offset : Nat
  deriving Inhabited

/-- What an attribute is on (attributes.allowed-position). -/
inductive Target where
  | crate | module | use | externCrate
  | function
  /-- An associated function: of an inherent implementation, of a trait, without a body or with one, and of the implementation of one. -/
  | method | required | provided | implemented
  | struct | enum | union | variant | field
  | trait | inherentImpl | traitImpl
  | typeAlias | associatedType | const | associatedConst | static
  | externBlock | foreignFunction | foreignStatic
  | macroRules | macroCall
  /-- An invocation that stands as a statement. -/
  | macroStatement
  | letStatement | expression | block | closure | arm
  | param | generic | exprField | patternField
  /-- The `...` of a function without a body. -/
  | variadic
  deriving DecidableEq, Repr, Inhabited

/-- The attributes of a form, which are looked at when everything is expanded: a path can lead to one of them, and a derive macro around it can have some (names.scopes.derive). -/
structure Attributed where
  module : ModId
  scope : ScopeId
  target : Target
  these : List Attribute
  /-- The attributes of the item that a variant or a field is in. -/
  around : List Attribute := []
  /-- Whether the attributes of tools can stand here (`docs/spec-issues/rust-attributes-of-expressions.md`). -/
  allowsTools : Bool := true
  deriving Inhabited

structure World where
  files : Std.HashMap String ByteArray := {}
  sources : Array SourceFile := #[]
  crates : Array Crate := #[]
  modules : Array Module := #[]
  items : Array Item := #[]
  macros : Array MacroDef := #[]
  scopes : Array TextScope := #[.start]
  /-- The scope behind each invocation, once it's expanded. -/
  slots : Array (Option ScopeId) := #[]
  imports : Array Import := #[]
  globs : Array Glob := #[]
  /-- The imports of both kinds whose module hasn't been found yet. -/
  openImports : Array Nat := #[]
  openGlobs : Array Nat := #[]
  /-- Whether anything was added since these were tried. -/
  hasNews : Bool := false
  /-- The first one is that of words that no macro has written. -/
  marks : Array Mark := #[default]
  /-- For each expansion the one that has written its invocation. The first one stands for the files. -/
  expansions : Array Nat := #[0]
  /-- The expansion whose result is being collected. -/
  inside : Nat := 0
  /-- Whether a name is taken now though an invocation in front of it isn't expanded yet, which could still give it to something else: "All name resolution candidates selected during macro expansion
  are considered speculative." (names.resolution.expansion.speculation) -/
  isSpeculative : Bool := false
  invocations : Array Invocation := #[]
  attributed : Array Attributed := #[]
  pending : Array Pending := #[]
  implementations : Array ItemId := #[]
  grammars : List (Edition × Bool × Ready.Grammar) := []
  /-- What broke a rule in a way that doesn't stop the search: the rule and the place. -/
  problems : Array (String × Nat) := #[]
  /-- What a macro has written that its place can't be, and the word at which that is seen. -/
  broken : List Word × Nat := ([], 0)
  /-- "Procedural macros run during compilation" (macro.proc.result/5): what the function of one gives for these token streams. Words that it writes itself get this mark. Whoever loads the crates with
  macros says it, for it takes their types. -/
  run : ItemId → (mark : Nat) → List (List Macro.TokenTree) → Macro.Ran := fun _ _ _ => .isOpen
  deriving Inhabited

/-- What is done to a world. It's still there when a rule is broken, for whoever is told of that wants to see the file. -/
def M (α : Type) : Type := World → Checked α × World

instance : Monad M where
  pure value := fun world => (.ok value, world)
  bind own next := fun world => match own world with
    | (.ok value, world) => next value world
    | (.refused why, world) => (.refused why, world)
    | (.undecided what place, world) => (.undecided what place, world)
    | (.unsupported rule place, world) => (.unsupported rule place, world)

instance : MonadStateOf World M where
  get := fun world => (.ok world, world)
  set world := fun _ => (.ok (), world)
  modifyGet f := fun world => let (value, world) := f world; (.ok value, world)

def ofChecked {α : Type} (own : Checked α) : M α := fun world => (own, world)

def refuse {α : Type} (rule : String) (offset : Nat) : M α := ofChecked (.refuse rule ⟨0, offset⟩)

/-- The file and the place in it that an offset stands for. All files of all crates are numbered one behind the other. -/
def World.placeOf (world : World) (offset : Nat) : String × Nat :=
  match world.sources.findRev? fun file => file.start ≤ offset with
  | some file => (file.path, offset - file.start)
  | none => ("", offset)

/-- The grammar for an edition, made once. -/
def grammarOf (edition : Edition) (isLibrary : Bool) : M Ready.Grammar := do
  let world ← get
  match world.grammars.find? fun (own, lib, _) => own == edition && lib == isLibrary with
  | some (_, _, grammar) => return grammar
  | none =>
    let grammar := ready edition isLibrary
    set { world with grammars := (edition, isLibrary, grammar) :: world.grammars }
    return grammar

def crateOf (module : ModId) : M Nat := return (← get).modules[module]!.crate

def grammarOfModule (module : ModId) : M Ready.Grammar := do
  let own := (← get).crates[← crateOf module]!
  grammarOf own.edition own.isLibrary

/-- The grammar for what stands behind a word: that of the crate whose macro has written it, or that of the file. -/
def grammarAt (mark : Nat) (module : ModId) : M Ready.Grammar := do
  let world ← get
  let crate := if mark == 0 then (world.modules[module]!).crate else (world.macros[(world.marks[mark]!).source]!).crate
  grammarOf world.crates[crate]!.edition world.crates[crate]!.isLibrary

def newScope (own : TextScope) : M ScopeId := modifyGet fun world => (world.scopes.size, { world with scopes := world.scopes.push own })
def newSlot : M Nat := modifyGet fun world => (world.slots.size, { world with slots := world.slots.push none })
def newItem (item : Item) : M ItemId := modifyGet fun world => (world.items.size, { world with items := world.items.push item })
def newModule (module : Module) : M ModId := modifyGet fun world => (world.modules.size, { world with modules := world.modules.push module })
def newMacro (own : MacroDef) : M MacroId :=
  modifyGet fun world => (world.macros.size, { world with macros := world.macros.push { own with expansion := world.inside } })
def newExpansion (parent : Nat) : M Nat := modifyGet fun world => (world.expansions.size, { world with expansions := world.expansions.push parent })

def problem (rule : String) (offset : Nat) : M Unit := modify fun world => { world with problems := world.problems.push (rule, offset) }

/-- "An item is private … may be accessed by the current module and its descendants." (vis.access) Whether something with this visibility may be used from a module. -/
def World.isVisible (world : World) (vis : Vis) (from' : ModId) : Bool :=
  match vis with
  | .everyone => true
  | .within module => go world.modules.size module from'
where
  go : Nat → ModId → ModId → Bool
    | 0, _, _ => false
    | most + 1, module, here => here == module || match (world.modules[here]!).parent with
      | some around => go most module around
      | none => false

/-- The module that a module or block stands in, without blocks: that of `self`. -/
def World.realModule (world : World) (module : ModId) : ModId :=
  go world.modules.size module
where
  go : Nat → ModId → ModId
    | 0, module => module
    | most + 1, module =>
      let own := world.modules[module]!
      if own.isBlock then (own.parent.map (go most)).getD module else module

/-- The narrower one of two visibilities of which one is inside of the other. -/
def World.narrower (world : World) (one other : Vis) : Vis :=
  match one, other with
  | .everyone, own | own, .everyone => own
  | .within a, .within b => if world.isVisible (.within a) b then .within b else .within a

/-- Put a name into a module. -/
def World.write (world : World) (module : ModId) (space : Space) (name : String) (own : Binding) : World :=
  { world with hasNews := true, modules := world.modules.modify module fun m => { m with entries := m.entries.alter name fun old => some ((old.getD {}).with space own) } }

/-- What becomes of what a module has under a name when there is a new binding for it. -/
inductive Merged where
  | same
  | changed (own : Binding)
  /-- "It is an error to introduce an item with a duplicate name of another item in the same namespace within the same module or block." (names.scopes.items.duplicate) -/
  | twice

def World.merged (world : World) (old : Option Binding) (own : Binding) : Merged :=
  match old with
  | none => .changed own
  | some old => match old.glob, own.glob with
    | none, none =>
      if old.use.isSome && old.use == own.use then (if old.res == own.res && old.isAmbiguous == own.isAmbiguous then .same else .changed own) else .twice
    | none, some _ => .same
    | some _, none => .changed own
    | some a, some b =>
      if a == b then (if old.res == own.res && old.vis == own.vis && old.isAmbiguous == own.isAmbiguous then .same else .changed own)
      else if old.res != own.res then (if old.isAmbiguous then .same else .changed { old with isAmbiguous := true })
      /- "The visibility of the name is the maximum visibility of the imports." (names.resolution.expansion.imports.ambiguity.glob-vs-glob) -/
      else if old.vis != own.vis && world.narrower old.vis own.vis == old.vis then .changed { old with vis := own.vis }
      else .same

/-- What an import that names it takes of a binding: nothing, if it may not be used there. Who could not use it before can't use it by the import either
(`docs/spec-issues/rust-reexports-of-private-items.md`). -/
def World.taken? (world : World) (id : Nat) (use : Import) (space : Space) (found : Binding) : Option Binding :=
  /- A crate can be given on by all who can name it: `rustc` only warns of it. -/
  let isCrate := match found.res with
    | .module id => (world.modules[id]!).parent.isNone
    | _ => false
  if world.isVisible found.vis use.module && (!use.isSelf || space == .type) then
    some { res := found.res, vis := if isCrate then use.vis else world.narrower use.vis found.vis, isAmbiguous := found.isAmbiguous, use := some id, expansion := use.expansion, offset := use.offset }
  else none

/-- What a glob import takes of a binding, which nobody can use by it who couldn't before. -/
def World.takenByGlob? (world : World) (id : Nat) (glob : Glob) (found : Binding) : Option Binding :=
  if world.isVisible found.vis glob.module then
    some { found with vis := world.narrower glob.vis found.vis, glob := some id, use := none, expansion := glob.expansion, offset := glob.offset }
  else none

/-- Put something under a name of a module, and under the names of all that import it from there. -/
def World.define (world : World) : (most : Nat) → List (ModId × Space × String × Binding) → World
  | 0, _ | _, [] => world
  | most + 1, (module, space, name, own) :: todo =>
    let m := world.modules[module]!
    let old := (m.entries[name]?).bind (·.in space)
    match world.merged old own with
    | .same => world.define most todo
    | .twice =>
      let rule := if own.use.isSome || old.any (·.use.isSome) then "items.use.restrictions.duplicate-name"
        else if m.isTrait then "names.scopes.associated-items.duplicate" else "names.scopes.items.duplicate"
      World.define { world with problems := world.problems.push (rule, own.offset) } most todo
    | .changed own =>
      let globs := m.globImporters
      let uses := (m.importers[name]?).getD []
      let world := world.write module space name own
      let todo := globs.foldl (fun todo id =>
        let glob := world.globs[id]!
        match world.takenByGlob? id glob own with
        | some taken => (glob.module, space, name, taken) :: todo
        | none => todo) todo
      let todo := uses.foldl (fun todo id =>
        let use := world.imports[id]!
        match world.taken? id use space own with
        | some taken => (use.module, space, use.name, taken) :: todo
        | none => todo) todo
      world.define most todo

/-- More than there are names. -/
def enough : Nat := 2 ^ 50

/-- Put an item under a name of a module. -/
def addEntry (module : ModId) (name : String) (space : Space) (res : Res) (vis : Vis) (offset : Nat) : M Unit :=
  modify fun world => world.define enough [(module, space, name, { res, vis, offset, expansion := world.inside })]

end Rust.Names
