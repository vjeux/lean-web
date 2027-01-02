import Rust.Names.Builtins

/-!
# What is looked at when everything is expanded (names.resolution.expansion.speculation)

"All name resolution candidates selected during macro expansion are considered speculative. Once the crate has been fully expanded, all speculative import resolutions are validated to ensure that
macro expansion did not introduce any new ambiguities."
-/

namespace Rust.Names

open Grammar Grammar.Reference Lexer Syntax

/-- Why an import of a name leads nowhere. -/
def World.whyOpen (world : World) (id : Nat) : String :=
  let use := world.imports[id]!
  let plain := "names.resolution.expansion.imports.intro"
  let ofBinding (found : Binding) : String :=
    if !world.isVisible found.vis use.module then "vis.access"
    /- Everybody who could use it by this import can't use it now, and no text says that this is wrong (`docs/spec-issues/rust-reexports-of-private-items.md`). -/
    else "vis.reexports.private-item"
  match use.path.names.reverse with
  | name :: before@(_ :: _) => match world.moduleOf use.module use.scope { use.path with names := before.reverse } true with
    | .yes (_, (rule, _) :: _) => rule
    | .yes (target, []) => if (world.modules[target]!).isTrait then "items.use.path.disallowed" else match (world.modules[target]!).entries[name.name]? with
      | some own => match own.ofType.or (if use.isSelf then none else own.ofValue.or own.ofMacro) with
        | some found => ofBinding found
        | none => plain
      | none => plain
    | _ => plain
  | _ => match world.followPath use.module use.scope use.path .type true, world.followPath use.module use.scope use.path .value true, world.followPath use.module use.scope use.path .macro true with
    | .yes (own, [], _), _, _ | _, .yes (own, [], _), _ | _, _, .yes (own, [], _) => ofBinding own
    | _, _, _ => plain

/-- What is wrong with an import that has found what it names. -/
def World.wrongInImport (world : World) (id : Nat) : List Wrong :=
  let use := world.imports[id]!
  let isSingle := use.path.names.length == 1
  match use.path.names with
  | [] => []
  | first :: _ =>
    let isLed := use.path.isLed
    let spaces : List Space := if isSingle then (if use.isSelf then [.type] else [.type, .value, .macro]) else [.type]
    /- The first name of the path, among all that it could refer to. -/
    let ambiguous := if isLed then [] else spaces.filterMap fun space =>
      /- A macro of textual scope can be imported, too: "Reexport with path-based scope from within `m`'s textual scope." (macro.decl.scope.path.reexport) -/
      let textual := if space == .macro then world.textualAt first use.module use.scope else []
      (world.ambiguity? use.expansion (textual ++ world.candidates space (fun _ => true) (some id) world.modules.size use.module use.scope first)).map fun rule => (rule, first.offset)
    /- "When `self` is used within brace syntax, the path preceding the brace group must resolve to a module, enumeration, or trait." (items.use.self.module) -/
    let parent := if use.isSelf then match world.followPath use.module use.scope use.path .type true with
        | .yes (found, [], _) => if (world.inside? found.res).isSome then [] else [("items.use.self.module", use.offset)]
        | _ => [] else []
    /- Names on the way, and the last one, which other modules can have by several glob imports. -/
    let onTheWay := if isSingle then [] else
      let results := [Space.type, .value, .macro].filterMap fun space => match world.followPath use.module use.scope use.path space true with
        | .yes (_, [], wrong) => some (wrong.filter fun (rule, _) => rule != "vis.access")
        | _ => none
      if results.any List.isEmpty then [] else (results.head?).getD []
    /- "The names `cfg` and `cfg_attr` are reserved in the macro attribute sub-namespace." (names.resolution.expansion.macros.reserved-names/1) -/
    let reserved := if !reservedAttributes.contains use.name then [] else match world.followPath use.module use.scope use.path .macro true with
      | .yes (found, [], _) => if world.isAttribute found.res || world.isDerive found.res then [("names.resolution.expansion.macros.reserved-names", use.offset)] else []
      | _ => []
    ambiguous ++ parent ++ onTheWay ++ reserved

/-- The macro that an invocation stands for now that all is there, and what is wrong with it. -/
def World.wrongInInvocation (world : World) (own : Invocation) : List Wrong :=
  match own.path.names, own.path.isGlobal with
  | [name], false =>
    let (module, scope) := world.siteOf name.mark own.module own.scope
    let wanted : Res → Bool := if world.isDerive (.macro own.found) then world.isDerive else if world.isAttribute (.macro own.found) then world.isAttribute else world.isBang
    /- "When an attribute is resolved, any bang-style macros in scope will be ignored." (names.namespaces.sub-namespaces.intro/2) -/
    let textual := if world.isBang (.macro own.found) then world.textualAt name own.module own.scope else []
    let all := textual ++ world.candidates .macro wanted none world.modules.size module scope { name with mark := 0 }
    match world.ambiguity? own.expansion all with
    | some rule => [(rule, own.offset)]
    | none => match all with
      /- "After expansion, names in the fully expanded AST must resolve to the same definition regardless of the order in which macros are expanded and imports are resolved."
      (names.resolution.expansion.expansion-order-stability) -/
      | first :: _ => if first.binding.res == .macro own.found then [] else [("names.resolution.expansion.expansion-order-stability", own.offset)]
      | [] => []
  /- A longer path may only lead through what may be used from here (vis.access), and its first name is resolved as that of an import is: "introduces an item that is ambiguous with its own base path"
  (names.resolution.expansion.speculation). -/
  | names, _ =>
    let ofFirst := match names.head? with
      | some first => if own.path.isLed then none else
        (world.ambiguity? own.expansion (world.candidates .type (fun _ => true) none world.modules.size own.module own.scope first)).map fun rule => (rule, first.offset)
      | none => none
    match ofFirst with
    | some wrong => [wrong]
    | none => match world.followPath own.module own.scope own.path .macro with
      | .yes (found, _, wrong) => if found.res == .macro own.found then wrong else [("names.resolution.expansion.expansion-order-stability", own.offset)]
      | _ => []

/-- All that is wrong with the imports, the invocations and the implementations of a crate from these numbers on, once everything is expanded. -/
def World.validated (world : World) (crate : Nat) (firstImport firstInvocation firstImplementation : Nat) : List Wrong :=
  let isOwn (module : ModId) : Bool := (world.modules[module]!).crate == crate
  let openOnes := world.openImports.toList.filterMap fun id =>
    let own := world.imports[id]!
    if isOwn own.module then some (world.whyOpen id, own.offset) else none
  let openGlobs := world.openGlobs.toList.filterMap fun id =>
    let own := world.globs[id]!
    if isOwn own.module then some ("names.resolution.expansion.imports.intro", own.offset) else none
  let imports := ((List.range (world.imports.size - firstImport)).map (· + firstImport)).flatMap fun id =>
    if isOwn (world.imports[id]!).module && !world.openImports.contains id then world.wrongInImport id else []
  let invocations := (world.invocations.toList.drop firstInvocation).flatMap fun own => if isOwn own.module then world.wrongInInvocation own else []
  /- "It is an error to introduce an item within a trait or implementation that is a duplicate of another item in the trait or impl in the same namespace." (names.scopes.associated-items.duplicate) -/
  let implementations := (world.implementations.toList.drop firstImplementation).flatMap fun id =>
    let own := world.items[id]!
    if !isOwn own.parent then [] else
      let (types, values) := (own.children.toList.map fun child => world.items[child]!).partition (·.kind == .typeAlias)
      (repeatedNames (types.map (·.name)) ++ repeatedNames (values.map (·.name))).map fun offset => ("names.scopes.associated-items.duplicate", offset)
  openOnes ++ openGlobs ++ imports ++ invocations ++ implementations

end Rust.Names
