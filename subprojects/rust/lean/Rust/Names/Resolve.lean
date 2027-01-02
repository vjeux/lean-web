import Rust.Names.World

/-!
# Looking names up in modules (names.resolution, paths, items.use)

"Name resolution is the process of tying paths and other identifiers to the declarations of those entities." (names.resolution.intro) A module has its names in one table, with those that it
imports. An import waits until its module is found, and gets then what this module has under its name, now and later, so that the order of imports says nothing.
-/

namespace Rust.Names

open Grammar Grammar.Reference Lexer Syntax

/-- What a look for a name gives. -/
inductive Found (α : Type) where
  | yes (own : α)
  | no
  /-- An import that may bind it, or a macro that may define it, isn't done yet. -/
  | wait
  deriving Inhabited, Repr

/-- The types of the language prelude: "`bool`", "`char` and `str`", "`i8` …", "`usize` and `isize`", "`f32` and `f64`" (names.preludes.lang.entities). The library's own source has two more. -/
def primitives : List String :=
  ["bool", "char", "str", "i8", "i16", "i32", "i64", "i128", "u8", "u16", "u32", "u64", "u128", "usize", "isize", "f32", "f64", "f16", "f128"]

/-- "An index of all built-in attributes" (attributes.builtin), without those of `diagnostic`. -/
def attributeNames : List String :=
  ["cfg", "cfg_attr", "test", "ignore", "should_panic", "derive", "automatically_derived", "macro_export", "macro_use", "proc_macro", "proc_macro_derive", "proc_macro_attribute", "allow", "expect", "warn",
   "deny", "forbid", "deprecated", "must_use", "link", "link_name", "link_ordinal", "no_link", "repr", "crate_type", "no_main", "export_name", "link_section", "no_mangle", "used", "crate_name", "inline",
   "cold", "naked", "no_builtins", "target_feature", "track_caller", "instruction_set", "doc", "no_std", "no_implicit_prelude", "path", "recursion_limit", "type_length_limit", "panic_handler",
   "global_allocator", "windows_subsystem", "feature", "non_exhaustive", "debugger_visualizer", "collapse_debuginfo"] ++
  /- Neither the Reference nor the FLS has this one, and `rustc` takes it without a feature (`docs/spec-issues/rust-optimize.md`). -/
  ["optimize"]

/-- The derive macros "defined in the language prelude" (attributes.derive.built-in), which is always in scope. -/
def derivesOfPrelude : List String := ["Clone", "Copy", "Debug", "Default", "Eq", "Hash", "Ord", "PartialEq", "PartialOrd"]

/-- "Despite `#![no_implicit_prelude]`, `rustc` currently brings certain macros implicitly into scope." (names.preludes.no_implicit_prelude.implicitly-imported-macros) -/
def macrosWithoutPrelude : List String :=
  ["assert", "cfg", "cfg_select", "column", "compile_error", "concat", "concat_bytes", "env", "file", "format_args", "include", "include_bytes", "include_str", "line", "module_path", "option_env", "panic",
   "stringify", "unreachable"]

/-- "`rustc` currently recognizes the tools" (attributes.tool.prelude). -/
def tools : List String := ["clippy", "rustfmt", "diagnostic", "miri", "rust_analyzer"]

/-- The module that a path can go on in: a module, an enum with its variants, or a trait with what is associated with it. -/
def World.inside? (world : World) : Res → Option ModId
  | .module id => some id
  | .item id => match (world.items[id]!).kind with
    | .enum inside | .trait inside => some inside
    | _ => none
  | _ => none

/-- Where the names of a word are looked up. "Macros by example have mixed-site hygiene. This means that loop labels, block labels, and local variables are looked up at the macro definition site while other symbols are looked up at the macro invocation
site." (macro.decl.hygiene.intro) Those of a `macro`, which only the library has, are all looked up where it's defined. -/
def World.siteOf (world : World) (mark : Nat) (module : ModId) (scope : ScopeId) : ModId × ScopeId :=
  go world.marks.size mark
where
  go : Nat → Nat → ModId × ScopeId
    | 0, _ => (module, scope)
    | most + 1, mark =>
      if mark == 0 then (module, scope)
      else
        let own := world.marks[mark]!
        let source := world.macros[own.source]!
        if source.isOpaque then (source.module, source.scope) else go most own.before

/-- "`$crate` will expand to a path to access items from the top level of the crate where the macro is defined" (paths.qualifiers.macro-crate.hygiene). "It refers to the crate defining the macro, and can be used
at the start of the path to look up items or macros which are not in scope at the invocation site." (macro.decl.hygiene.crate) -/
def World.crateOfMark (world : World) (mark : Nat) (module : ModId) : ModId :=
  if mark == 0 then world.crates[(world.modules[module]!).crate]!.root
  else world.crates[(world.macros[(world.marks[mark]!).source]!).crate]!.root

/-- The macro that has this name in textual scope: "the most recent declaration will shadow the previous one unless it has gone out of scope" (macro.decl.scope.textual.shadow). Where an
invocation stands in between that isn't expanded yet, nobody can say: then comes its slot, unless nothing else gets on and the name is taken on trial. -/
def World.textual (world : World) (name : String) : (most : Nat) → ScopeId → Except Nat (Option MacroId)
  | 0, _ => .ok none
  | most + 1, scope =>
    match world.scopes[scope]! with
    | .start => .ok none
    | .macro id before => if (world.macros[id]!).name == name then .ok (some id) else world.textual name most before
    | .expansion slot before => match world.slots[slot]! with
      | some behind => world.textual name most behind
      | none => if world.isSpeculative then world.textual name most before else .error slot

def World.textual? (world : World) (scope : ScopeId) (name : String) : Option MacroId :=
  match world.textual name world.scopes.size scope with
  | .ok found => found
  | .error _ => none

def rootOf (module : ModId) : M ModId := do
  let world ← get
  return world.crates[(world.modules[module]!).crate]!.root

def World.crateAt (world : World) (module : ModId) : Crate := world.crates[(world.modules[module]!).crate]!

/-- Whether a macro of the library has written a word. That may have what is there for the library alone, such as the attribute `thread_local` and attributes in front of any expression (spec 073 DEC-8). -/
def World.isOfLibrary (world : World) (mark : Nat) : Bool :=
  mark != 0 && (world.crates[(world.macros[(world.marks[mark]!).source]!).crate]!).isLibrary

/-- The edition that a word was written in: that of the crate whose macro has written it. "The edition used for this purpose is determined by the token" (expr.method.edition2021). -/
def World.editionOf (world : World) (mark : Nat) (module : ModId) : Edition :=
  if mark == 0 then (world.crateAt module).edition
  else (world.crates[(world.macros[(world.marks[mark]!).source]!).crate]!).edition

/-- What a module has under a name, if that is what is wanted. "Items and named imports are allowed to shadow names from glob imports" (items.use.glob.shadowing). -/
def World.lookupIn (world : World) (module : ModId) (space : Space) (name : String) (wanted : Res → Bool := fun _ => true) : Found Binding :=
  match (world.modules[module]!).entries[name]? with
  | some own => match (own.in space).filter (wanted ·.res) with
    | some binding => if binding.glob.isSome && 0 < own.waiting then .wait else .yes binding
    | none => if 0 < own.waiting then .wait else .no
  | none => .no

/-- A macro of the `macro_use` prelude. "In the 2015 edition, the `no_implicit_prelude` attribute does not affect the `macro_use` prelude. Starting in the 2018 edition, the attribute does remove the
`macro_use` prelude." (names.preludes.no_implicit_prelude.edition2018) With `rustc` the attribute leaves only those of the 2015 edition that an `extern crate` has imported, and not "all macros exported from the
standard library" (`docs/spec-issues/rust-macros-without-a-prelude.md`). -/
def Crate.used? (crate : Crate) (hasNoPrelude : Bool) (name : String) : Option MacroId :=
  let all := (crate.macroUse.lookup name).or (crate.macroUseOfStd.lookup name)
  if !hasNoPrelude || macrosWithoutPrelude.contains name then all else if crate.edition.isFrom .e2018 then none else crate.macroUse.lookup name

/-- A name of the language prelude, which "is always in scope" (names.preludes.lang). -/
def World.ofLanguage? (world : World) (space : Space) (name : String) : Option Res :=
  match space with
  | .type => if primitives.contains name then some (.primitive name) else none
  | .macro =>
    if attributeNames.contains name then some (.attribute name)
    else if derivesOfPrelude.contains name then
      (world.macros.findIdx? fun own => match own.body with
        | .builtin other => other == name
        | _ => false).map .macro
    else none
  | .value => none

/-- The first name of a path, where nothing in front says where to look: in the blocks around and the module, then in the preludes, which "are layered such that one shadows another"
(names.scopes.prelude.layers). -/
def World.followHead (world : World) (space : Space) (wanted : Res → Bool := fun _ => true) : (most : Nat) → (module : ModId) → (scope : ScopeId) → Ident → Found Binding
  | 0, _, _, _ => .no
  | most + 1, module, scope, name =>
    let (module, scope) := world.siteOf name.mark module scope
    match world.lookupIn module space name.name wanted with
    | .no =>
      let own := world.modules[module]!
      match own.isBlock, own.parent with
      | true, some around => world.followHead space wanted most around scope { name with mark := 0 }
      | _, _ =>
        let crate := world.crates[own.crate]!
        let extern := if space == .type && !own.hasNoPrelude then crate.externs.lookup name.name else none
        let tool := space == .type && !own.hasNoPrelude && tools.contains name.name
        let used := if space == .macro then (crate.used? own.hasNoPrelude name.name).filter (wanted <| .macro ·) else none
        let std := match own.hasNoPrelude, crate.prelude with
          | false, some prelude => world.lookupIn prelude space name.name wanted
          | _, _ => .no
        match extern, used with
        | some (root, vis), _ => .yes { res := .module root, vis }
        | _, some id => .yes { res := .macro id, vis := .everyone }
        | none, none =>
          if tool then .yes { res := .tool name.name, vis := .everyone }
          else match std with
            | .yes found => .yes { found with vis := .everyone }
            | .wait => .wait
            | .no =>
              match (world.ofLanguage? space name.name).filter wanted with
              | some res => .yes { res, vis := .everyone }
              | none => .no
    | other => other

/-- What a path names, what is left of it where only types can tell, and the rules that it breaks with their places. -/
abbrev Followed := Binding × List Ident × List (String × Nat)

/-- Go on from what the beginning of a path names, or as far as it leads through modules, enums and traits: what is left then can only be resolved "once type information is available"
(names.resolution.intro). "Additionally, even though `$crate` allows a macro to refer to items within its own crate when expanding, its use has no effect on visibility. An item or macro referred to must still be visible from the
invocation site." (macro.decl.hygiene.vis) `wrong` has the rules that names on the way break, which may not be used from here or are ambiguous. -/
def World.goOn (world : World) (module : ModId) (space : Space) : Binding → List Ident → (wrong : List (String × Nat)) → Found Followed
  | found, [], wrong => .yes (found, [], wrong)
  | found, next :: rest, wrong =>
    match world.inside? found.res with
    | none =>
      match found.res with
      | .item _ | .primitive _ | .tool _ => .yes (found, next :: rest, wrong)
      | _ => .no
    | some inside =>
      if next.name == "super" && !next.isRaw then
        match (world.modules[world.realModule inside]!).parent with
        | some around => world.goOn module space { res := .module (world.realModule around), vis := .everyone } rest wrong
        | none => .no
      else if next.name == "self" && !next.isRaw then world.goOn module space found rest wrong
      else
        match world.lookupIn inside (if rest.isEmpty then space else .type) next.name with
        | .yes one =>
          let wrong := if world.isVisible one.vis module then wrong else ("vis.access", next.offset) :: wrong
          world.goOn module space one rest (if one.isAmbiguous then ("names.resolution.expansion.imports.ambiguity.glob-vs-glob", next.offset) :: wrong else wrong)
        | .wait => .wait
        | .no => match found.res with
          | .item _ => .yes (found, next :: rest, wrong)
          | _ => .no

/-- Follow a path to what it names. -/
def World.followPath (world : World) (module : ModId) (scope : ScopeId) (path : Path) (space : Space) (isUse : Bool := false) : Found Followed :=
  match path.names with
  | [] => .no
  | first :: rest =>
    let crate := world.crateAt module
    let whole (res : Res) : Found Followed := world.goOn module space { res, vis := .everyone } rest []
    let goes : Found Binding → Found Followed
      | .yes found => world.goOn module space found rest (if found.isAmbiguous then [("names.resolution.expansion.imports.ambiguity.glob-vs-glob", first.offset)] else [])
      | .wait => .wait
      | .no => .no
    let space1 : Space := if rest.isEmpty then space else .type
    let site := (world.siteOf first.mark module scope).1
    let isWord (word : String) : Bool := first.name == word && !first.isRaw && !path.isGlobal
    if first.name == "$crate" then whole (.module (world.crateOfMark first.mark module))
    /- "`crate` resolves the path relative to the current crate." "`self` resolves the path relative to the current module." "`super` in a path resolves to the parent module." (paths.qualifiers) -/
    else if isWord "crate" then whole (.module (world.crateAt site).root)
    else if isWord "self" then whole (.module (world.realModule site))
    else if isWord "super" then
      match (world.modules[world.realModule site]!).parent with
      | some around => whole (.module (world.realModule around))
      | none => .no
    else if path.isGlobal then
      /- "Beginning with the 2018 Edition, paths starting with `::` resolve from crates in the extern prelude." (paths.qualifiers.global-root.edition2018) -/
      if crate.edition.isFrom .e2018 then
        match crate.externs.lookup first.name with
        | some (root, _) => whole (.module root)
        | none => if first.name == crate.name then whole (.module crate.root) else .no
      else goes (world.lookupIn crate.root space1 first.name)
    else if isUse && !crate.edition.isFrom .e2018 then
      /- "In the 2015 edition, `use` paths are relative to the crate root." "The 2015 edition does not allow use declarations to reference the extern prelude."
      (items.use.path.edition2018) -/
      goes (world.lookupIn crate.root space1 first.name)
    else
      match if space == .macro && rest.isEmpty then world.textual? scope first.name else none with
      | some id =>
        /- "Macros have an implicit visibility of `pub(crate)`. `#[macro_export]` changes the implicit visibility to `pub`." (macro.decl.scope.path-based.visibility) -/
        let own := world.macros[id]!
        .yes ({ res := .macro id, vis := if own.isExported then .everyone else .within (world.crates[own.crate]!).root }, [], [])
      | none => goes (world.followHead space1 (fun _ => true) world.modules.size module scope first)

/-- The module that a path names, and the rules that the path breaks. -/
def World.moduleOf (world : World) (module : ModId) (scope : ScopeId) (path : Path) (isUse : Bool) : Found (ModId × List (String × Nat)) :=
  if path.names.isEmpty then .yes ((world.crateAt module).root, [])
  else match world.followPath module scope path .type isUse with
    | .yes (found, [], wrong) => match world.inside? found.res with
      | some inside => .yes (inside, wrong)
      | none => .no
    | .yes _ | .no => .no
    | .wait => .wait

/-- One import has found a thing for its name. -/
def World.hasFound (world : World) (use : Import) : World :=
  { world with modules := world.modules.modify use.module fun m => { m with entries := m.entries.alter use.name fun old => old.map fun own => { own with waiting := own.waiting - 1 } } }

/-- Nobody gets a name by an import if nobody outside could use it: in one namespace at least it has to be visible as far as the import is, and a crate is for all who can name it. -/
def World.givenOn (world : World) (use : Import) (all : List (Space × Binding)) : List (Space × Binding) :=
  if all.any fun (_, own) => own.vis == use.vis || world.narrower use.vis own.vis == use.vis then all else []

/-- The bindings that a module has under a name, for an import of it. -/
def World.offered (world : World) (id : Nat) (use : Import) (target : ModId) (name : String) : List (Space × Binding) :=
  match (world.modules[target]!).entries[name]? with
  | some own =>
    let all := [Space.type, .value, .macro].filterMap fun space => do return (space, ← world.taken? id use space (← own.in space))
    world.givenOn use all
  | none => []

def World.complain (world : World) (wrong : List (String × Nat)) : World := if wrong.isEmpty then world else { world with problems := world.problems ++ wrong }

/-- As if no import were looking for this name. -/
def World.withoutWaiting (world : World) (module : ModId) (name : String) : World :=
  let clear (m : Module) : Module := { m with entries := m.entries.alter name fun old => old.map fun own => { own with waiting := 0 } }
  { world with modules := world.modules.modify module clear }

/-- List an import with the module that it takes a name from. -/
def World.listen (world : World) (target : ModId) (name : String) (id : Nat) : World :=
  let add (m : Module) : Module := { m with importers := m.importers.alter name fun old => some (id :: old.getD []) }
  { world with modules := world.modules.modify target add }

/-- "Macros can be re-exported to give them path-based scope from a module other than the crate root" (macro.decl.scope.path.reexport), the "Use declaration re-export" (macro.decl.scope.path-based.intro). Try an
import: whether it's done, which one is once it has a binding. It is listed with its module then, to get what this has later under the name. -/
def World.tryImport (world : World) (id : Nat) : Bool × World :=
  let use := world.imports[id]!
  let bind (world : World) (wrong : List (String × Nat)) (all : List (Space × Binding)) : World :=
    (world.hasFound use |>.complain wrong).define enough (all.map fun (space, own) => (use.module, space, use.name, own))
  match use.path.names.reverse with
  | name :: before@(_ :: _) =>
    match world.moduleOf use.module use.scope { use.path with names := before.reverse } true with
    | .yes (target, wrong) =>
      if (world.modules[target]!).isTrait then (false, world)
      else if name.name == "super" && !name.isRaw then
        match (world.modules[world.realModule target]!).parent with
        | some around => (true, bind world wrong [(.type, { res := .module (world.realModule around), vis := use.vis, use := some id, expansion := use.expansion, offset := use.offset })])
        | none => (false, world)
      else
        match world.offered id use target name.name with
        | [] => (false, world)
        | all => (true, bind (world.listen target name.name id) wrong all)
    | _ => (false, world)
  | _ =>
    /- "When `macro_rules!` is used to define a macro, the macro enters the scope after the definition" (macro.decl.scope.textual.intro), also when another macro writes that in front of this. -/
    let isWaiting := !use.path.isGlobal && match use.path.names with
      | [name] => match world.textual name.name world.scopes.size use.scope with
        | .error _ => true
        | .ok _ => false
      | _ => false
    /- A single name is looked up where it stands, and that can't be what this import binds itself. -/
    let others := world.withoutWaiting use.module use.name
    let found := [Space.type, .value, .macro].filterMap fun space =>
      match others.followPath use.module use.scope use.path space true with
      | .yes (own, [], _) => (world.taken? id use space own).map fun own => (space, own)
      | _ => none
    /- What is there as a type or a value already doesn't wait for it. -/
    if isWaiting && found.all (·.1 == .macro) then (false, world) else
    let found := world.givenOn use found
    if found.isEmpty then (false, world) else (true, bind world [] found)

/-- Try a glob import: once its module is found, it gets all that this has and will have. -/
def World.tryGlob (world : World) (id : Nat) : Bool × World :=
  let glob := world.globs[id]!
  match world.moduleOf glob.module glob.scope glob.path true with
  | .yes (target, wrong) =>
    let world := world.complain wrong
    if glob.isEmpty then (true, world)
    else if (world.modules[target]!).isTrait then (true, world.complain [("items.use.path.disallowed", glob.offset)])
    else if glob.isPrelude then
      (true, { world with crates := world.crates.modify (world.modules[glob.module]!).crate fun own => { own with prelude := some target } })
    else if target == glob.module then (true, world.complain [("items.use.glob.self-import", glob.offset)])
    else
      let world := { world with modules := world.modules.modify target fun m => { m with globImporters := m.globImporters.push id } }
      let all := (world.modules[target]!).entries.fold (fun all name own => [Space.type, .value, .macro].foldl (fun all space =>
        match own.in space with
        | some found => match world.takenByGlob? id glob found with
          | some taken => (glob.module, space, name, taken) :: all
          | none => all
        | none => all) all) []
      (true, world.define enough all)
  | _ => (false, world)

/-- Try all imports that are open, again and again until none of them gets on. -/
def World.settleImports : (most : Nat) → World → World
  | 0, world => world
  | most + 1, world =>
    if !world.hasNews then world
    else
      let uses := world.openImports
      let globs := world.openGlobs
      let world := { world with openImports := #[], openGlobs := #[], hasNews := false }
      let (left, world) := globs.foldl (fun (left, world) id => let (isDone, world) := world.tryGlob id; (if isDone then left else left.push id, if isDone then { world with hasNews := true } else world)) (#[], world)
      let (waiting, world) := uses.foldl (fun (left, world) id => let (isDone, world) := world.tryImport id; (if isDone then left else left.push id, if isDone then { world with hasNews := true } else world)) (#[], world)
      World.settleImports most { world with openImports := waiting ++ world.openImports, openGlobs := left ++ world.openGlobs }

def settleImports : M Unit := modify fun world => if world.hasNews then world.settleImports enough else world

/-- A new import. It counts for its name until it has found what it imports. -/
def newImport (own : Import) : M Unit := modify fun world =>
  let id := world.imports.size
  { world with
    imports := world.imports.push { own with expansion := world.inside }, openImports := world.openImports.push id, hasNews := true
    modules := world.modules.modify own.module fun m => { m with entries := m.entries.alter own.name fun old => let old := old.getD {}; some { old with waiting := old.waiting + 1 } } }

def newGlob (own : Glob) : M Unit := modify fun world =>
  { world with globs := world.globs.push { own with expansion := world.inside }, openGlobs := world.openGlobs.push world.globs.size, hasNews := true }

/-- What a module has under a name, once all imports are settled. -/
def lookupIn (module : ModId) (space : Space) (name : String) : M (Option Binding) := do
  settleImports
  match (← get).lookupIn module space name with
  | .yes own => return some own
  | _ => return none

/-- Follow a path, once all imports are settled. A name on it that may not be used from here breaks a rule. -/
def followPath (module : ModId) (scope : ScopeId) (path : Path) (space : Space) : M (Option (Binding × List Ident)) := do
  settleImports
  match (← get).followPath module scope path space with
  | .yes (found, rest, wrong) =>
    modify fun world => world.complain wrong
    return some (found, rest)
  | _ => return none

/-- "Macros are split into two sub-namespaces, one for function-like macros, and the other for attributes and derives. Resolution candidates from the incorrect sub-namespace are ignored."
(names.resolution.expansion.macros.intro) -/
def builtinDerives : List String :=
  ["Clone", "Copy", "Debug", "Default", "Eq", "PartialEq", "Ord", "PartialOrd", "Hash", "ConstParamTy", "UnsizedConstParamTy", "CoercePointee", "From", "Reborrow", "CoerceShared"]

def builtinAttributes : List String :=
  ["derive", "derive_const", "test", "bench", "test_case", "global_allocator", "alloc_error_handler", "cfg_accessible", "cfg_eval", "define_opaque", "autodiff_forward", "autodiff_reverse", "offload_kernel",
   "contracts_ensures", "contracts_requires", "eii", "unsafe_eii", "eii_declaration"]

def World.isBang (world : World) : Res → Bool
  | .macro id => match (world.macros[id]!).body with
    | .builtin name => !builtinDerives.contains name && !builtinAttributes.contains name
    | .rules _ => true
    | .procedural flavor _ _ => flavor == .function
  | _ => false

def World.isDerive (world : World) : Res → Bool
  | .macro id => match (world.macros[id]!).body with
    | .builtin name => builtinDerives.contains name
    | .rules _ => false
    | .procedural flavor _ _ => flavor == .derive
  | _ => false

/-- The names that no attribute macro can have (names.resolution.expansion.macros.reserved-names/1). -/
def reservedAttributes : List String := ["cfg", "cfg_attr"]

/-- The attributes that the library exports as macros (attributes.derive.stdlib, attributes.testing.test.stdlib, runtime.global_allocator.stdlib). They are names of the language, too, where no prelude is. -/
def attributeMacros : List String := ["derive", "test", "global_allocator"]

def World.isAttribute (world : World) : Res → Bool
  | .macro id => match (world.macros[id]!).body with
    | .builtin name => builtinAttributes.contains name
    | .rules _ => false
    | .procedural flavor _ _ => flavor == .attribute
  | .attribute _ => true
  | _ => false

/-- What kind of macro is looked for. -/
inductive Wanted where
  | bang
  | derive
  | attribute
  deriving DecidableEq

def World.isWanted (world : World) : Wanted → Res → Bool
  | .bang => world.isBang
  | .derive => world.isDerive
  | .attribute => world.isAttribute

/-- Something that a name could refer to where it stands. -/
structure Candidate where
  binding : Binding
  /-- The module whose name it is, or in which its textual scope begins. What comes from a prelude has none. -/
  module : Option ModId := none
  isTextual : Bool := false

/-- The textual macros of a name in front of a place, the last one first. -/
def World.allTextual (world : World) (name : String) : (most : Nat) → ScopeId → List Candidate
  | 0, _ => []
  | most + 1, scope =>
    match world.scopes[scope]! with
    | .start => []
    | .macro id before =>
      let own := world.macros[id]!
      let rest := world.allTextual name most before
      if own.name == name then { binding := { res := .macro id, vis := .everyone, expansion := own.expansion, offset := own.offset }, module := some own.module, isTextual := true } :: rest else rest
    | .expansion slot before => world.allTextual name most ((world.slots[slot]!).getD before)

/-- Those that a name could refer to where it stands. -/
def World.textualAt (world : World) (name : Ident) (module : ModId) (scope : ScopeId) : List Candidate :=
  world.allTextual name.name world.scopes.size (world.siteOf name.mark module scope).2

/-- Whether the beginning of a path says itself where to look: `::a`, `crate::a`, `self::a`, `super::a`, `$crate::a` (paths.qualifiers). -/
def Path.isLed (path : Path) : Bool :=
  path.isGlobal || match path.names with
    | first :: _ => first.name == "$crate" || ["crate", "self", "super"].any first.isWord
    | [] => false

/-- Go on as if the invocations that aren't expanded yet gave no macro of a name that is looked for, until one more is expanded. -/
def speculate : M Unit := modify fun world => { world with isSpeculative := true, hasNews := true }
def isSure : M Unit := modify fun world => { world with isSpeculative := false }

/-- All that a name could refer to where it stands, from the inside out, without what this import itself binds. -/
def World.candidates (world : World) (space : Space) (wanted : Res → Bool) (not : Option Nat) : (most : Nat) → ModId → ScopeId → Ident → List Candidate
  | 0, _, _, _ => []
  | most + 1, module, scope, name =>
    let (module, scope) := world.siteOf name.mark module scope
    let own := world.modules[module]!
    let here := match (own.entries[name.name]?).bind (·.in space) with
      | some binding => if wanted binding.res && !(not.isSome && binding.use == not) then [{ binding, module := some module : Candidate }] else []
      | none => []
    here ++ match own.isBlock, own.parent with
      | true, some around => world.candidates space wanted not most around scope { name with mark := 0 }
      | _, _ =>
        let crate := world.crates[own.crate]!
        let plain (res : Res) : Candidate := { binding := { res, vis := .everyone } }
        let used := if space == .macro then ((crate.used? own.hasNoPrelude name.name).map fun id => plain (.macro id)).toList.filter (wanted ·.binding.res) else []
        let preludes := if own.hasNoPrelude then used else
          (if space == .type then ((crate.externs.lookup name.name).map fun (root, _) => plain (.module root)).toList ++ (if tools.contains name.name then [plain (.tool name.name)] else []) else [])
            ++ used
            ++ (match crate.prelude.map fun prelude => world.lookupIn prelude space name.name wanted with
              | some (.yes found) => [{ binding := { found with glob := none, expansion := 0 } }]
              | _ => [])
        preludes ++ (((world.ofLanguage? space name.name).filter wanted).map plain).toList

/-- Whether an expansion is in another one, or is it. -/
def World.isInside (world : World) (outer : Nat) : (most : Nat) → Nat → Bool
  | 0, _ => false
  | most + 1, inner => inner == outer || (inner != 0 && world.isInside outer most (world.expansions[inner]!))

/-- Whether a module or block is strictly inside of another one. -/
def World.isBelow (world : World) (outer inner : ModId) : Bool := inner != outer && world.isVisible (.within outer) inner

/-- The rule by which a name can't be resolved here, for something further out is called so too (names.resolution.expansion.imports.ambiguity, names.resolution.expansion.macros.ambiguity). Which
scopes count as outer ones no text says: all preludes do (`docs/spec-issues/rust-ambiguous-with-a-prelude.md`). -/
def World.ambiguity? (world : World) (expansion : Nat) : List Candidate → Option String
  | [] => none
  | chosen :: others =>
    let others := others.filter (·.binding.res != chosen.binding.res)
    let depth := world.expansions.size
    if chosen.binding.isAmbiguous then some "names.resolution.expansion.imports.ambiguity.glob-vs-glob"
    /- "Names in imports and macro invocations may not be resolved through glob imports when there is another candidate available in an outer scope." -/
    else if chosen.binding.glob.isSome && !others.isEmpty then some "names.resolution.expansion.imports.ambiguity.glob-vs-outer"
    /- "Macro reexports are ambiguous when they would shadow a textual macro candidate for the same name in an outer scope." -/
    else if chosen.isTextual && others.any fun other => !other.isTextual && match chosen.module, other.module with
        | some outer, some inner => world.isBelow outer inner
        | _, _ => false then some "names.resolution.expansion.imports.ambiguity.path-vs-textual-macro"
    /- "Candidates inside of macro expansions are ambiguous when they would shadow a candidate for the same name from outside of the first candidate's macro expansion and the invocation of the name
    being resolved is also from outside of the first candidate's macro expansion." -/
    else
      let own := chosen.binding.expansion
      if own != 0 && !world.isInside own depth expansion && others.any fun other => !world.isInside own depth other.binding.expansion then
        some "names.resolution.expansion.macros.ambiguity.more-expanded-vs-outer"
      else none

end Rust.Names
