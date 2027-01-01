import Rust.Names.Derive
import Rust.Names.Expand
import Rust.Names.Validate

/-!
# Expanding until no invocation is left (names.resolution.expansion)

"After expansion-time name resolution, the AST must not contain any unexpanded macro invocations. Every macro invocation resolves to a valid definition that exists in the final AST or in an
external crate." (names.resolution.expansion.unresolved-invocations)
-/

namespace Rust.Names

open Grammar Grammar.Reference Lexer Syntax

/-- What was found of the macro of an invocation. -/
inductive Sought where
  | found (id : MacroId)
  /-- It may still come from what isn't expanded yet. -/
  | wait

/-- "When a macro is invoked by an unqualified identifier, it is first looked up in textual scoping. If this does not yield any results, then it is looked up in path-based scoping."
(macro.decl.scope.unqualified) -/
def seek (module : ModId) (scope : ScopeId) (path : Path) (isDerive : Bool) : M Sought := do
  settleImports
  let world ← get
  let wanted : Res → Bool := if isDerive then world.isDerive else world.isBang
  let path := match path.names with
    | [name] =>
      /- "… to have an implicit `$crate::` prefix" (macro.decl.scope.macro_export.local_inner_macros) -/
      if !path.isGlobal && name.mark != 0 && (world.macros[(world.marks[name.mark]!).source]!).hasLocalInner then { path with names := [{ name with name := "$crate" }, name] } else path
    | _ => path
  match path.names with
  | [name] =>
    if !path.isGlobal then
      let (site, inner) := world.siteOf name.mark module scope
      match world.textual name.name world.scopes.size inner with
      | .ok (some id) => return .found id
      | .error _ => return .wait
      | .ok none =>
        match world.followHead .macro wanted world.modules.size site inner { name with mark := 0 } with
        | .yes { res := .macro id, .. } => return .found id
        | _ => return .wait
  | _ => pure ()
  match world.followPath module scope path .macro with
  | .yes ({ res := .macro id, .. }, [], _) => return .found id
  | _ => return .wait

/-- The marks that the words of a transcriber have, which are those of the definition. -/
def marksIn : List Macro.Transcriber → (seen : List Nat) → List Nat
  | [], seen => seen
  | .word own :: rest, seen => marksIn rest (if seen.contains own.mark then seen else own.mark :: seen)
  | .often parts separator _ :: rest, seen =>
    let seen := marksIn parts seen
    let seen := match separator with
      | some own => if seen.contains own.mark then seen else own.mark :: seen
      | none => seen
    marksIn rest seen
  | _ :: rest, seen => marksIn rest seen

/-- New marks for an expansion of a macro: one for each that its own words have. -/
def newMarks (source : MacroId) (expansion : Nat) (before : List Nat) : M (Nat → Nat) := do
  let world ← get
  let start := world.marks.size
  let before := if before.contains 0 then before else 0 :: before
  set { world with marks := before.foldl (fun all one => all.push { before := one, source, expansion }) world.marks }
  let table := before.mapIdx fun i one => (one, start + i)
  return fun mark => (table.lookup mark).getD start

/-- The marks in all rules of a macro. Nearly all have the one of a file. -/
def marksOfRules (rules : List Macro.Rule) : List Nat := rules.foldl (fun seen rule => marksIn rule.transcriber seen) []

mutual
/-- The words of an item that a macro has matched, in its place: it can stand behind attributes, and in a trait or an implementation, and it reads as the same item there. -/
def unwrapped : Node → List Word
  | .leaf (.fragment .Item tree) => unwrapped tree
  | .leaf word => [word]
  | .node _ parts => unwrappedAll parts

def unwrappedAll : List Node → List Word
  | [] => []
  | part :: parts => unwrapped part ++ unwrappedAll parts
end

/-- Words as the one production that stands for a place where a macro is invoked. -/
def readAt (grammar : Ready.Grammar) (place : Place') (words : List Word) (offset : Nat) : M (List Node) := do
  let n : Name := match place with
    | .items | .derived _ => .Item
    | .associated _ => .AssociatedItem
    | .foreign _ => .ExternalItem
  let words := words.flatMap fun word => match word with
    | .fragment .Item tree => unwrapped tree
    | own => [own]
  match readMany grammar n words.toArray with
  | .ok trees => return trees
  | .error i =>
    modify fun world => { world with broken := (words, i) }
    let place := match words[i]? with
      | some (.token own _ _) => if own.offset == 0 then offset else own.offset
      | _ => offset
    refuse (unit n) place

/-- "`cfg_select` expands to the payload of the first arm whose configuration predicate evaluates to true. If the entire payload is wrapped in curly braces, the braces are removed during expansion.
The configuration predicate `_` always evaluates to true." (cfg.cfg_select) -/
def select (grammar : Ready.Grammar) (options : List Option') (offset : Nat) (fragment : Macro.Fragment := .expr) : (most : Nat) → List Word → Checked (List Word)
  | 0, _ | _, [] =>
    /- "It is a compile error if none of the predicates evaluate to true." (cfg.cfg_select.fallthrough) -/
    .refuse "cfg.cfg_select.fallthrough" ⟨0, offset⟩
  | most + 1, words => do
    let predicate := words.takeWhile fun word => !word.hasText "=>"
    let behind := (words.drop predicate.length).drop 1
    let holds ← match predicate with
      | [one] => if one.hasText "_" then .ok true else test predicate
      | _ => test predicate
    let (payload, rest) :=
      if (behind.head?).any (·.hasText "{") then
        let length := Macro.treeLength 0 behind
        ((behind.take (length - 1)).drop 1, behind.drop length)
      else
        /- An expression, in which a comma can stand between generic arguments. -/
        match (fragment.take grammar behind.toArray 0 { known := Array.replicate (behind.length + 1) [] }).1 with
        | some (own, length) => (own, behind.drop length)
        | none => ([], [])
    if holds then return payload
    select grammar options offset fragment most (if (rest.head?).any (·.hasText ",") then rest.drop 1 else rest)
where
  test (predicate : List Word) : Checked Bool :=
    match read grammar .ConfigurationPredicate predicate.toArray with
    | .ok tree => match predicateOf tree with
      | [own] => .ok (own.holds options)
      | _ => .refuse "cfg.cfg_select.syntax" ⟨0, offset⟩
    | .error _ => .refuse "cfg.cfg_select.syntax" ⟨0, offset⟩

/-- Expand an invocation whose macro was found, and collect what comes out. -/
def expandOne (own : Pending) (id : MacroId) : M Unit := do
  let expansion ← newExpansion own.expansion
  let world ← get
  let collected (place : Place') (trees : List Node) : M Unit := do
    modify fun world => { world with inside := expansion }
    let scope ← collectAll deep own.module place own.scope trees
    modify fun world => { world with inside := 0, slots := world.slots.set! own.slot (some scope) }
  let definition := world.macros[id]!
  let here := world.crates[(world.modules[own.module]!).crate]!
  let source := world.crates[definition.crate]!
  /- What the library writes may have what only the library has. -/
  let grammar ← if source.isLibrary then grammarOf source.edition true else grammarOf here.edition here.isLibrary
  if let .builtin "include" := definition.body then
    /- "… Parses a file as an expression or an item according to the context. … The path provided … is found relative to the current file" (core::include). -/
    let path := (own.words.head?.bind stringOf?).getD ""
    let (from', _) := (← get).placeOf own.offset
    let tree ← readSource here (fileOfModule.clean (fileOfModule.directoryOf from' ++ "/" ++ path))
    collected own.place ((partsOf tree).filter (isA .Item))
    return
  let words ← match definition.body, own.place with
    | .rules rules, _ =>
      let mark ← newMarks id expansion (marksOfRules rules.rules)
      match rules.expand grammar own.words mark with
      | .ok out => pure out
      | .error (rule, _) => refuse rule own.offset
    | .builtin name, .derived item =>
      let mark ← newMarks id expansion [0]
      let world ← get
      let type := world.items[item]!
      let children := type.children.toList.map fun child => world.items[child]!
      ofChecked (derived name false mark type children (fieldsOf grammar here.options))
    | .builtin name, _ =>
      if name == "cfg_select" then ofChecked (select grammar here.options own.offset .expr (own.words.length + 1) own.words)
      else if name == "global_asm" then
        discard (newItem { kind := .globalAsm, name := { name := "", offset := own.offset }, parent := own.module, tree := .node .Item (own.words.map .leaf), vis := .everyone, scope := own.scope })
        pure []
      else ofChecked (.unsupported s!"macro.invocation.intro: {name}" ⟨0, own.offset⟩)
  let trees ← readAt grammar own.place words own.offset
  let place := match own.place with
    | .derived _ => .items
    | other => other
  collected place trees

/-- "The maximum depth for potentially infinitely-recursive compile-time operations like macro expansion or auto-dereference", which the attribute `recursion_limit` sets, and `rustc` takes 128 without
one (attributes.limits.recursion_limit). -/
def recursionLimit (attributes : List Attribute) : Nat :=
  ((attributes.find? (·.is "recursion_limit")).bind Attribute.text?).bind String.toNat? |>.getD 128

/-- "It uses the MetaNameValueStr syntax to specify the recursion depth." (attributes.limits.recursion_limit.syntax) -/
def isLimit (own : Attribute) : Bool :=
  match own.text? with
  | some text => !text.isEmpty && text.all Char.isDigit
  | none => false

/-- Expand what can be expanded, in the order of the text, until nothing is left. What an invocation has written comes before what stands behind it, since it can define macros for that. Those whose
macro can't be found yet are tried again once all others are done. -/
def expandAll : (most : Nat) → (work : List Pending) → (waiting : Array Pending) → (hasMoved : Bool) → M Unit
  | 0, work, _, _ => refuse "attributes.limits.recursion_limit.intro" ((work.head?.map (·.offset)).getD 0)
  | most + 1, [], waiting, hasMoved =>
    match waiting[0]? with
    | none => return
    | some own =>
      if hasMoved then expandAll most waiting.toList #[] false
      else refuse "names.resolution.expansion.unresolved-invocations" own.offset
  | most + 1, own :: work, waiting, hasMoved => do
    match ← seek own.module own.scope own.path (own.place matches .derived _) with
    | .wait => expandAll most work (waiting.push own) hasMoved
    | .found id =>
      let world ← get
      let crate := world.crates[(world.modules[own.module]!).crate]!
      if recursionLimit crate.attributes ≤ own.depth then refuse "attributes.limits.recursion_limit.intro" own.offset
      modify fun world => { world with invocations := world.invocations.push { module := own.module, scope := own.scope, path := own.path, expansion := own.expansion, found := id, offset := own.offset } }
      expandOne own id
      let more := (← get).pending.toList.map fun one => { one with depth := own.depth + 1 }
      modify fun world => { world with pending := #[] }
      expandAll most (more ++ work) waiting true

/-- What the compiler gets for a crate. -/
structure Source where
  name : String
  /-- Its first file, such as `src/lib.rs`. -/
  file : String
  edition : Edition := .e2024
  isLibrary : Bool := false
  options : List Option' := linux.options
  /-- The crates that are "provided to the compiler (as with the `--extern` flag with `rustc`)" (names.preludes.extern.intro). -/
  externs : List String := []

/-- Load a crate: its files, its modules, its items, with all macros that stand for items expanded. -/
def loadCrate (source : Source) : M Nat := do
  let before ← get
  let (firstImport, firstInvocation, firstImplementation) := (before.imports.size, before.invocations.size, before.implementations.size)
  let number := before.crates.size
  let options := source.options ++ if source.isLibrary then linux.libraryOptions else []
  let crate : Crate := { name := source.name, root := 0, edition := source.edition, isLibrary := source.isLibrary, options }
  let grammar ← grammarOf source.edition source.isLibrary
  let tree ← readSource crate source.file
  let (attributes, isThere) ← ofChecked (activeInCrate grammar options (attributesOf tree))
  for limit in attributes.filter (·.is "recursion_limit") do
    if !isLimit limit then problem "attributes.limits.recursion_limit.syntax" limit.offset
  let directory := "/".intercalate (source.file.splitOn "/").dropLast
  let root ← newModule { crate := number, parent := none, name := source.name, directory, fileDirectory := directory, hasNoPrelude := hasAttribute "no_implicit_prelude" attributes }
  let world ← get
  let rootOfCrate (name : String) : Option ModId := (world.crates.find? (·.name == name)).map (·.root)
  /- "The `core` crate is always added to the extern prelude." "The `std` crate is added as long as the `no_std` attribute is not specified in the crate root." (names.preludes.extern) -/
  let hasNoStd := hasAttribute "no_std" attributes || hasAttribute "no_core" attributes
  let given := (if hasAttribute "no_core" attributes then [] else ["core"]) ++ (if hasNoStd then [] else ["std"]) ++ source.externs
  let externs := given.filterMap fun name => (rootOfCrate name).map fun root => (name, root, Vis.everyone)
  /- "`std::prelude::rust_2024`", or that of `core` (names.preludes.std.module). -/
  let base := if hasAttribute "no_core" attributes then none else if hasNoStd then rootOfCrate "core" else rootOfCrate "std"
  let macroUse := (base.map (exportedMacros world)).getD []
  modify fun world => { world with crates := world.crates.push { crate with root, externs, macroUse, attributes } }
  if let some base := base then
    match ← lookupIn base .type "prelude" with
    | some { res := .module prelude, .. } =>
      match ← lookupIn prelude .type s!"rust_{source.edition.year}" with
      | some { res := .module prelude, .. } => modify fun world => { world with crates := world.crates.modify number fun own => { own with prelude := some prelude } }
      | _ => pure ()
    | _ => pure ()
  /- "Before the 2018 edition, `std` is injected into the crate root by default. If `no_std` is specified, `core` is injected instead." (names.preludes.extern.no_std.edition2018) -/
  if !source.edition.isFrom .e2018 then
    if let some base := base then addEntry root (if hasNoStd then "core" else "std") .type (.module base) (.within root) 0
  if isThere then discard (collectAll deep root .items 0 ((partsOf tree).filter (isA .Item)))
  let pending := (← get).pending.toList
  modify fun world => { world with pending := #[] }
  expandAll (2 ^ 40) pending #[] false
  settleImports
  let world ← get
  let wrong := world.validated number firstImport firstInvocation firstImplementation
  modify fun world => world.complain wrong
  return number

end Rust.Names
