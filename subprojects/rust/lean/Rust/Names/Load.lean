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
  /-- An attribute of the language, which an import can have given another name. -/
  | language (name : String)
  /-- It may still come from what isn't expanded yet. -/
  | wait

/-- "Macros invocations can be resolved via two kinds of scopes" (macro.invocation.name-resolution). "When a macro is invoked by an unqualified identifier (not part of a multi-part path), it is first looked up
in textual scoping. If this does not yield any results, then it is looked up in path-based scoping. If the macro's name is qualified with a path, then it is only looked up in path-based scoping."
(macro.decl.scope.unqualified) So "textual scope name bindings for macros shadow path-based scope bindings to macros" (macro.decl.scope.textual.shadow-path-based). -/
def seek (module : ModId) (scope : ScopeId) (path : Path) (kind : Wanted := .bang) : M Sought := do
  settleImports
  let world ← get
  let wanted : Res → Bool := world.isWanted kind
  let path := match path.names with
    | [name] =>
      /- "… to have an implicit `$crate::` prefix" (macro.decl.scope.macro_export.local_inner_macros) -/
      if !path.isGlobal && name.mark != 0 && (world.macros[(world.marks[name.mark]!).source]!).hasLocalInner then { path with names := [{ name with name := "$crate" }, name] } else path
    | _ => path
  match path.names with
  | [name] =>
    if !path.isGlobal then
      let (site, inner) := world.siteOf name.mark module scope
      /- "Macros are split into two sub-namespaces": `macro_rules!` defines no attributes (names.resolution.expansion.macros.intro). -/
      match if kind != .bang then .ok none else world.textual name.name world.scopes.size inner with
      | .ok (some id) => return .found id
      | .error _ => return .wait
      | .ok none =>
        match world.followHead .macro wanted world.modules.size site inner { name with mark := 0 } with
        | .yes { res := .macro id, .. } => return .found id
        | .yes { res := .attribute name, .. } => return .language name
        | _ => return .wait
  | _ => pure ()
  match world.followPath module scope path .macro with
  | .yes ({ res := .macro id, .. }, [], _) => return if wanted (.macro id) then .found id else .wait
  | .yes ({ res := .attribute name, .. }, [], _) => return .language name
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

/-- The production of what stands where a macro is invoked: "Item positions, including items in `extern` blocks", "Inherent and trait implementations" and "Trait definitions" (macro.proc.proc_macro.invocation/6,
macro.proc.proc_macro.invocation/7, macro.proc.proc_macro.invocation/8). -/
def Place'.production : Place' → Name
  | .items | .derived _ | .attributed .. => .Item
  | .associated _ => .AssociatedItem
  | .foreign _ => .ExternalItem

/-- What a derive macro has written as items. "The output `TokenStream` must be a (possibly empty) set of items" (macro.proc.derive.output/2; macros.fls_my93neopj9x0/2), and `rustc` drops what stands from the first token on with which no item
begins (`docs/spec-issues/rust-procedural-macros.md`). -/
def readDerived (grammar : Ready.Grammar) (words : Array Word) : Except Nat (List Node) :=
  let depth := (words.size + 1) * 400
  let (all, memo) := run grammar words (parse grammar words depth) .free 1000 (.many (.name .Item true)) { trees := [], to := 0 } { known := Array.replicate (words.size + 1) [] }
  let place := all.foldl (fun most own => max most own.to) 0
  if memo.furthest / 64 ≤ place / 64 then readMany grammar .Item (words.extract 0 (place / 64)) else .error (memo.furthest / 64)

/-- Words as the one production that stands for a place where a macro is invoked: "Items including associated items" (macro.invocation.item), "External blocks" (macro.invocation.extern). "If the macro invocation appears as
part of an associated item, an item within an external block, or another macro invocation, the output is required to constitute zero or more items" (macros.fls_y20pmwo3v3uu/1, macros.fls_vd3dzvr6re19/1), and "It is a static
error if the output `proc_macro::TokenStream` does not constitute zero or more items" of an attribute macro as well (macros.fls_z6xfhf71w10a/2). -/
def readAt (grammar : Ready.Grammar) (place : Place') (words : List Word) (offset : Nat) (isDerived : Bool := false) : M (List Node) := do
  let n := place.production
  match if isDerived then readDerived grammar words.toArray else readMany grammar n words.toArray with
  | .ok trees => return trees
  | .error i =>
    modify fun world => { world with broken := (words, i) }
    let place := match words[i]? with
      | some (.token own _ _) => if own.offset == 0 then offset else own.offset
      | _ => offset
    refuse (unit n) place

/-- An arm of a `cfg_select!`: whether its predicate holds, and its payload. -/
abbrev Arm' := Bool × List Word

/-- The arms of a `cfg_select!`, each with a predicate in front of `=>` and a tree of tokens in braces or an expression behind it, and with a comma between two of them, which may be left out behind braces and
behind an expression that ends in a block (cfg.cfg_select.syntax). Such an expression ends there as a statement would, but for `.` and `?`, and its tokens are what the macro expands to, which are read again in
their place (`docs/spec-issues/rust-arms-of-cfg-select.md`). -/
def armsOf (grammar : Ready.Grammar) (options : List Option') (offset : Nat) : (most : Nat) → List Word → Checked (List Arm')
  | 0, _ | _, [] => .ok []
  | most + 1, words => do
    let predicate := words.takeWhile fun word => !word.hasText "=>"
    let behind := (words.drop predicate.length).drop 1
    if behind.isEmpty then .refuse "cfg.cfg_select.syntax" ⟨0, offset⟩
    let holds ← match predicate with
      | [one] => if one.hasText "_" then .ok true else test predicate
      | _ => test predicate
    let (payload, length, isBlock) ←
      if (behind.head?).any (·.hasText "{") then
        let length := Macro.treeLength 0 behind
        pure ((behind.take (length - 1)).drop 1, length, true)
      else
        let all := behind.toArray
        let ways := (parseFrom grammar .ExpressionWithBlockNoAttrs all .statement).1.toList.map (·, true) ++ (parseFrom grammar .ExpressionWithoutBlockNoAttrs all .statement).1.toList.map (·, false)
        let ways := ways.filter fun (own, _) => own.to % 64 == 0
        match ways.foldl (fun best one => match best with
          | some (own, _) => if own.to < one.1.to then some one else best
          | none => some one) none with
        | some (own, isBlock) => pure (behind.take (own.to / 64), own.to / 64, isBlock)
        | none => .refuse "cfg.cfg_select.syntax" ⟨0, offset⟩
    let rest := behind.drop length
    let others ← match rest with
      | [] => pure []
      | comma :: more => if comma.hasText "," then armsOf grammar options offset most more else if isBlock then armsOf grammar options offset most rest else .refuse "cfg.cfg_select.syntax" ⟨0, offset⟩
    return (holds, payload) :: others
where
  test (predicate : List Word) : Checked Bool :=
    match read grammar .ConfigurationPredicate (predicate.flatMap (metaWords true)).toArray with
    | .ok tree => match predicateOf tree with
      | [own] => .ok (own.holds options)
      | _ => .refuse "cfg.cfg_select.syntax" ⟨0, offset⟩
    | .error _ => .refuse "cfg.cfg_select.syntax" ⟨0, offset⟩

/-- "`cfg_select` expands to the payload of the first arm whose configuration predicate evaluates to true. If the entire payload is wrapped in curly braces, the braces are removed during expansion.
The configuration predicate `_` always evaluates to true." (cfg.cfg_select) `isValid` says whether a payload can stand where the macro is invoked: "each right-hand side must be a syntactically valid
expansion for the position in which the macro is invoked" (cfg.cfg_select.well-formed). -/
def select (grammar : Ready.Grammar) (options : List Option') (offset : Nat) (isValid : List Word → Bool) (words : List Word) : Checked (List Word) := do
  let arms ← armsOf grammar options offset (words.length + 1) words
  /- "It is a compile error if none of the predicates evaluate to true." (cfg.cfg_select.fallthrough) -/
  let some (_, payload) := arms.find? (·.1) | .refuse "cfg.cfg_select.fallthrough" ⟨0, offset⟩
  if arms.all fun (_, payload) => isValid payload then return payload else .refuse "cfg.cfg_select.well-formed" ⟨0, offset⟩

/-- Call the function of a procedural macro: "As functions, they must either return syntax, panic, or loop endlessly." (macro.proc.result/1) "Panics are caught by the compiler and are turned into a compiler
error." (macro.proc.result/3) "The first is to panic." (macro.proc.error/2) What comes back stands where it's invoked, and "Procedural macros are unhygienic" (macro.proc.hygiene/1): "they behave as if the
output token stream was simply written inline to the code it's next to" (macro.proc.hygiene/2), and it's "affected by external items and also affects external imports" (macro.proc.hygiene/3). So the words that the macro
writes itself are to have the mark that the name of the macro has there, which `run` gets for that, and the others keep theirs: no function that writes any is computed yet (`Rust.Values.runnerOf`). By the FLS, "Procedural macros consume one or more streams of tokens and produce a stream of tokens" (macros.fls_ejbddhggstd2/2): "The `TokenTree` of the macro invocation is transformed into a corresponding `proc_macro::TokenStream`"
(macros.fls_srtqkdceaz5t/1), "The macro implementation function is called with the `proc_macro::TokenStream` as its sole argument", or "with the two `proc_macro::TokenStreams` as the two arguments", and "It is a static error
if the macro implementation function call fails" (macros.fls_mi92etjtpamu/1, 2, macros.fls_tbe2qq7whq10/1, 2, macros.fls_ul7nhfyvyzh/1, 2). -/
def runProcedural (id : MacroId) (grammar : Ready.Grammar) (function : ItemId) (path : Path) (arguments : List (List Word)) (offset : Nat) : M (List Word) := do
  let world ← get
  /- "The macros may not be used from the crate where they are defined, and can only be used when imported in another crate." (macro.proc.def/2) -/
  if (world.macros[id]!).crate + 1 == world.crates.size then refuse "macro.proc.def" offset
  let mark := (path.names.getLast?.map (·.mark)).getD 0
  match world.run function mark (arguments.map Macro.treesOf) with
  | .returned trees => return Macro.wordsOf grammar.classes trees
  | .panicked => refuse "macro.proc.result" offset
  | .isOpen => ofChecked (.unsupported "macro.proc.intro" ⟨0, offset⟩)

/-- Expand an invocation whose macro was found, and collect what comes out: "a macro invocation expands a macro at compile time and replaces the invocation with the result of the macro"
(macro.invocation.intro), and "The macro invocation is replaced with the result of the macro transcriber" (macros.fls_lakpily1zwfl/1). -/
def expandOne (own : Pending) (id : MacroId) : M Unit := do
  let expansion ← newExpansion own.expansion
  let world ← get
  let isInTrait := world.isTrait own.place
  let collected (place : Place') (trees : List Node) : M Unit := do
    modify fun world => { world with inside := expansion }
    let scope ← collectAll deep own.module place own.scope trees
    modify fun world => { world with inside := 0, slots := world.slots.set! own.slot (some scope), hasNews := true }
  let definition := world.macros[id]!
  let here := world.crates[(world.modules[own.module]!).crate]!
  let source := world.crates[definition.crate]!
  /- What the library writes may have what only the library has. -/
  let grammar ← if definition.body matches .builtin "cfg_select" then grammarAt ((own.path.names.getLast?.map (·.mark)).getD 0) own.module
    else if source.isLibrary then grammarOf source.edition true else grammarOf here.edition here.isLibrary
  if let .builtin "include" := definition.body then
    /- "Parses a file as an expression or an item according to the context. … The included file is located relative to the current file" (core::include). What stands in an implementation, a trait or an
    external block is neither. Nobody expands a macro here that writes the path. -/
    if !(own.place matches .items) then refuse "core::include" own.offset
    let some path := own.words.head?.bind stringOf? | ofChecked (.unsupported "core::include: a path that a macro writes" ⟨0, own.offset⟩)
    let (from', _) := (← get).placeOf own.offset
    let tree ← readSource here (besideFile from' path) "core::include" own.offset (syntaxRule := "core::include")
    /- No text says that an inner attribute can't stand there (`docs/open-points.md`). -/
    if let some inner := (partsOf tree).find? (isA .InnerAttribute) then refuse "core::include" (offsetOf inner)
    collected own.place ((partsOf tree).filter (isA .Item))
    return
  let words ← match definition.body, own.place with
    | .rules rules, _ =>
      let mark ← newMarks id expansion (marksOfRules rules.rules)
      match rules.expand grammar own.words mark (if here.isLibrary then fun _ => none else wrongAsRead? (world.editionOf · own.module) false) with
      | .ok out => pure out
      | .error (rule, _) => refuse rule own.offset
    /- "A function-like macro invocation of a function-like procedural macro will pass what is inside the delimiters of the macro invocation as the input `TokenStream` argument and replace the entire macro
    invocation with the output `TokenStream` of the function." (macro.proc.proc_macro.behavior/1) "The sole parameter of the macro implementation function captures the token stream produced from the `DelimitedTokenTree` of
    the macro invocation, excluding outer `Delimiters`" (macros.fls_fbgal48cgj44/1), and "The macro invocation is replaced with the returned `proc_macro::TokenStream`" (macros.fls_n8beqlt54rhy/1). "The output `TokenStream`
    must be a (possibly empty) set of items. These items are appended following the input item within the same module or block" (macro.proc.derive.output/2, macro.proc.derive.output/3): "Returned syntax either replaces or
    adds the syntax depending on the kind of procedural macro" (macro.proc.result/2). In the FLS it "is appended to the enclosing block expression or module where the related `EnumDeclaration`, `StructDeclaration`, or
    `UnionDeclaration` resides" (macros.fls_my93neopj9x0/1). -/
    | .procedural _ function _, _ => runProcedural id grammar function own.path [own.words] own.offset
    | .builtin name, .derived item =>
      let mark ← newMarks id expansion [0]
      let world ← get
      let type := world.items[item]!
      let children := type.children.toList.map fun child => world.items[child]!
      ofChecked (derived name false mark type children (fieldsOf grammar here.options))
    | .builtin name, _ =>
      if name == "cfg_select" then ofChecked (select grammar here.options own.offset (fun words => (readMany grammar own.place.production words.toArray).toOption.any fun trees =>
        (wrongAsReadIn? (world.editionOf · own.module) isInTrait trees).isNone) own.words)
      else if name == "global_asm" then
        discard (newItem { kind := .globalAsm, name := { name := "", offset := own.offset }, parent := own.module, tree := .node .Item (own.words.map .leaf), vis := .everyone, scope := own.scope })
        pure []
      /- "Causes compilation to fail with the given error message when encountered." (core::compile_error) It's one of the "two ways of reporting errors" that procedural macros have (macro.proc.error/1,
      macro.proc.error/3). -/
      else if name == "compile_error" then refuse "core::compile_error" own.offset
      else ofChecked (.unsupported s!"macro.invocation.intro: {name}" ⟨0, own.offset⟩)
  let trees ← readAt grammar own.place words own.offset (isDerived := own.place matches .derived _ && definition.body matches .procedural ..)
  if !here.isLibrary then
    let world ← get
    if let some (rule, _) := wrongAsReadIn? (world.editionOf · own.module) isInTrait trees then refuse rule own.offset
  let place := match own.place with
    | .derived _ => .items
    | other => other
  collected place trees

/-- "Attribute macros can only be used on" (macro.proc.attribute.use-positions/1) "Items" (macro.proc.attribute.use-positions/2), "Items in `extern` blocks" (macro.proc.attribute.use-positions/3), "Inherent and trait
implementations" (macro.proc.attribute.use-positions/4) and "Trait definitions" (macro.proc.attribute.use-positions/5), and here stands nothing else.
"The item to which the attribute is applied is replaced by the zero or more items in the returned `TokenStream`." (macro.proc.attribute.behavior/4; macros.fls_z6xfhf71w10a/1), so "Attribute macros are used to replace items with other items" (macros.fls_l3epi1dqpi8o/2). The macro gets "the rest of the item,
including other attributes on the item" (macro.proc.attribute.behavior/3): "The second function parameter of the macro implementation function captures the token stream produced from the related item, including all outer
attributes that apply to that item" (macros.fls_knjsslplv5ri/1), "without the invoking attribute" (macros.fls_mpgh22bi8caz/1, 2). "For any outline modules present in the macro's input, only the tokens of the module
declaration are passed" (macro.proc.attribute.outline-mod/1), and no file is read before: what it captures "excludes the contents of the source file of any outline module that is, or is declared within, the related item"
(macros.fls_yJma4E9orknX/1). "Attribute macros are active" (attributes.activity.intro/4): the attribute is gone then, and nobody looks at the others before, so "Inert helper attributes used by procedural macro
attributes applied to items are also allowed" (items.fn.param-attributes.parsed-attributes/1). -/
def expandAttribute (own : Pending) (id : MacroId) (function : ItemId) (place : Place') (tree : Node) (attributes : List Attribute) (number : Nat) : M Unit := do
  let some invoking := attributes[number]? | return
  /- "Attribute macros cannot be used as an inner attribute." (macro.proc.attribute.inner/1) -/
  if invoking.isInner then refuse "macro.proc.attribute.inner" own.offset
  /- "An attribute macro is invoked using an attribute of the form `#[SimplePath]`, or `#[SimplePath DelimitedTokenTree]`" (macros.fls_rzn48xylk4yj/1, macros.fls_78400zh02sdq/1, macros.fls_eyesmvuwpjn1/1). Neither has an
  `unsafe(…)`, and no macro is among the attributes that are unsafe (attributes.safety). -/
  if let .value _ := invoking.input then refuse "macros.fls_rzn48xylk4yj" own.offset
  if invoking.isUnsafe then refuse "attributes.safety" own.offset
  let grammar ← grammarOfModule own.module
  let others := (attributes.zipIdx.filter fun (one, i) => i != number && !one.isInner).map (·.1)
  let inside := ((partsOf tree).filter fun part => !isA .OuterAttribute part).flatMap (·.leaves)
  let words ← runProcedural id grammar function own.path [invoking.inputOfMacro, others.flatMap (·.wordsInFile grammar) ++ inside] own.offset
  let expansion ← newExpansion own.expansion
  let trees ← readAt grammar place words own.offset
  let world ← get
  if !(world.crateAt own.module).isLibrary then
    if let some (rule, _) := wrongAsReadIn? (world.editionOf · own.module) (world.isTrait place) trees then refuse rule own.offset
  modify fun world => { world with inside := expansion }
  let scope ← collectAll deep own.module place own.scope trees
  modify fun world => { world with inside := 0, slots := world.slots.set! own.slot (some scope), hasNews := true }

/-- "The maximum depth for potentially infinitely-recursive compile-time operations like macro expansion or auto-dereference", which the attribute `recursion_limit` sets, and `rustc` takes 128 without
one (attributes.limits.recursion_limit). -/
def recursionLimit (attributes : List Attribute) : Nat :=
  ((attributes.find? (·.is "recursion_limit")).bind Attribute.text?).bind String.toNat? |>.getD 128

/-- Go on with an item whose attribute is the library's `derive`, `test` or `global_allocator`, under whatever name it stood there. -/
def goOnWith (own : Pending) (name : String) : M Unit := do
  let .attributed place tree attributes number := own.place | return
  /- "They cannot import … tool attributes" (items.use.path.disallowed), and `rustc` takes no other attribute of the language by another name
  (`docs/spec-issues/rust-attributes-through-imports.md`). -/
  if !attributeMacros.contains name then refuse (if attributeNames.contains name then "names.resolution.expansion.macros.ambiguity.built-in-attr" else "attributes.kind") own.offset
  let attributes := attributes.mapIdx fun i one => if i == number then { one with path := [{ name, offset := one.offset }], isGlobal := false, isFound := true } else one
  modify fun world => { world with inside := own.expansion }
  let scope ← collectWith (collectAll deep) own.module place own.scope tree attributes
  modify fun world => { world with inside := 0, slots := world.slots.set! own.slot (some scope), hasNews := true }

/-- Go on with an item whose attribute turned out to be a helper of a derive macro behind it: "`rustc` currently allows derive helpers to be used before the macro that introduces them."
(macro.proc.derive.attributes.scope/2) -/
def goOnWithHelper (own : Pending) : M Unit := do
  let .attributed place tree attributes number := own.place | return
  let attributes := attributes.mapIdx fun i one => if i == number then { one with isHelper := true } else one
  modify fun world => { world with inside := own.expansion }
  let scope ← collectWith (collectAll deep) own.module place own.scope tree attributes
  modify fun world => { world with inside := 0, slots := world.slots.set! own.slot (some scope), hasNews := true }

/-- Whether a derive macro on the same item has the attribute that an invocation is as a helper: one that stands behind it, or any of them. -/
def isHelperOf (own : Pending) (isBehind : Bool) : M Bool := do
  let .attributed _ _ attributes number := own.place | return false
  let [name] := own.path.names | return false
  let grammar ← grammarOfModule own.module
  let world ← get
  let derives := (attributes.zipIdx.filter fun (_, i) => !isBehind || number < i).map (·.1)
  return !own.path.isGlobal && ((helpersOf world grammar own.module own.scope derives).filter (· != "default")).contains name.name

/-- Expand what can be expanded, in the order of the text. Macros may be invoked in "`macro_rules` transcribers" (macro.invocation.nested), too, so what comes out is expanded again. What an invocation has written comes before what stands behind it, since it can define macros for that. Those whose macro can't be found yet
are tried again once all others are done, until none gets on: these are left. Says whether any was expanded. -/
def expandAll : (most : Nat) → (work : List Pending) → (waiting : Array Pending) → (hasMoved hasAny : Bool) → M (Array Pending × Bool)
  | 0, work, _, _, _ => refuse "attributes.limits.recursion_limit.intro" ((work.head?.map (·.offset)).getD 0)
  | most + 1, [], waiting, hasMoved, hasAny => if waiting.isEmpty || !hasMoved then return (waiting, hasAny) else expandAll most waiting.toList #[] false hasAny
  | most + 1, own :: work, waiting, hasMoved, hasAny => do
    let kind : Wanted := match own.place with
      | .derived _ => .derive
      | .attributed .. => .attribute
      | _ => .bang
    match ← seek own.module own.scope own.path kind with
    | .wait =>
      if !(← isHelperOf own false) then return ← expandAll most work (waiting.push own) hasMoved hasAny
      isSure
      goOnWithHelper own
      let more := (← get).pending.toList
      modify fun world => { world with pending := #[] }
      expandAll most (more ++ work) waiting true true
    | .language name =>
      isSure
      goOnWith own name
      let more := (← get).pending.toList
      modify fun world => { world with pending := #[] }
      expandAll most (more ++ work) waiting true true
    | .found id =>
      isSure
      let world ← get
      let crate := world.crates[(world.modules[own.module]!).crate]!
      if recursionLimit crate.attributes ≤ own.depth then refuse "attributes.limits.recursion_limit.intro" own.offset
      modify fun world => { world with invocations := world.invocations.push { module := own.module, scope := own.scope, path := own.path, expansion := own.expansion, found := id, offset := own.offset } }
      match own.place, (world.macros[id]!).body with
        | .attributed place tree attributes number, .procedural _ function _ =>
          /- "Such derive helpers used out of order may not shadow other attribute macros." (macro.proc.derive.attributes.scope/3) -/
          if ← isHelperOf own true then refuse "macro.proc.derive.attributes.scope" own.offset
          expandAttribute own id function place tree attributes number
        | .attributed .., .builtin name => goOnWith own name
        | .attributed .., .rules _ => goOnWith own ""
        | _, _ => expandOne own id
      let more := (← get).pending.toList.map fun one => { one with depth := own.depth + 1 }
      modify fun world => { world with pending := #[] }
      expandAll most (more ++ work) waiting true true

/-- "After expansion-time name resolution, the AST must not contain any unexpanded macro invocations." (names.resolution.expansion.unresolved-invocations) -/
def refuseOpen (own : Pending) : M Unit :=
  refuse (if own.place matches .attributed .. then "attributes.kind" else "names.resolution.expansion.unresolved-invocations") own.offset

/-- Expand all. An invocation can wait for an import whose own name is a macro that stands in front of both of them, and the import for what the invocation writes: so once none gets on, one is expanded
as if those in front gave nothing for its name, and it's looked at again when all is there (`World.validated`). -/
def expandWhole : (most : Nat) → List Pending → M Unit
  | 0, work => refuse "attributes.limits.recursion_limit.intro" ((work.head?.map (·.offset)).getD 0)
  | most + 1, work => do
    let (left, _) ← expandAll (2 ^ 40) work #[] false false
    let some first := left[0]? | return
    speculate
    let (left, hasMoved) ← expandAll (2 ^ 40) left.toList #[] false false
    isSure
    if !hasMoved then refuseOpen first
    expandWhole most left.toList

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
  /-- "If one or more command line flags are specified, all `crate_type` attributes will be ignored in favor of only building the artifacts specified by command line." (link.type/2) -/
  crateType : Option String := none

/-- Load a crate: its files, its modules, its items, with all macros that stand for items expanded. -/
def loadCrate (source : Source) : M Nat := do
  let before ← get
  let (firstImport, firstInvocation, firstImplementation) := (before.imports.size, before.invocations.size, before.implementations.size)
  let number := before.crates.size
  /- "`--crate-type=proc-macro`, `#![crate_type = "proc-macro"]`" (link.proc-macro/1): the attribute counts where no flag says it (link.type/2), and it stands in no `cfg_attr`
  (cfg.cfg_attr.attr-restriction), so it's there before any condition is asked. "The compiler will automatically set the `proc_macro` configuration option." (link.proc-macro/3) "Set when the crate being
  compiled is being compiled with the `proc_macro` crate type." (cfg.proc_macro/1) -/
  let plain := source.options ++ if source.isLibrary then linux.libraryOptions else []
  let crate : Crate := { name := source.name, root := 0, edition := source.edition, isLibrary := source.isLibrary, options := plain, hasStd := source.name == "std" }
  let grammar ← grammarOf source.edition source.isLibrary
  let tree ← readSource crate source.file
  let isProcMacro := match source.crateType with
    | some type => type == "proc-macro"
    | none => (attributesOf tree).any fun own => own.is "crate_type" && own.text? == some "proc-macro"
  let options := plain ++ if isProcMacro then [("proc_macro", none)] else []
  let crate := { crate with options, isProcMacro }
  let (attributes, isThere) ← ofChecked (activeInCrate grammar options (attributesOf tree))
  /- The language with a feature that isn't stable is another one (spec 073 DEC-8). -/
  if !source.isLibrary then
    if let some own := attributes.find? fun own => own.is "feature" && match own.input with
        | .list words => !words.isEmpty
        | _ => false then
      ofChecked (.unsupported "attributes.builtin: #![feature]" ⟨0, own.offset⟩)
  let directory := "/".intercalate (source.file.splitOn "/").dropLast
  let root ← newModule { crate := number, parent := none, name := source.name, directory, fileDirectory := directory, hasNoPrelude := hasAttribute "no_implicit_prelude" attributes }
  let world ← get
  let rootOfCrate (name : String) : Option ModId := (world.crates.find? (·.name == name)).map (·.root)
  /- "The `core` crate is always added to the extern prelude." "The `std` crate is added as long as the `no_std` attribute is not specified in the crate root." (names.preludes.extern) -/
  let hasNoStd := hasAttribute "no_std" attributes || hasAttribute "no_core" attributes
  /- "External crate names referenced in a path" are "restricted to the ASCII subset" (ident.ascii-limitations, lexical-elements.fls_w473jevurlt1), and one that the compiler is given has no other name. -/
  if source.externs.any (!isAscii ·) then refuse "ident.ascii-limitations" 0
  let given := (if hasAttribute "no_core" attributes then [] else ["core"]) ++ (if hasNoStd then [] else ["std"]) ++ source.externs
  let externs := given.filterMap fun name => (rootOfCrate name).map fun root => (name, root, Vis.everyone)
  /- "`std::prelude::rust_2024`", or that of `core` (names.preludes.std.module). -/
  let base := if hasAttribute "no_core" attributes then none else if hasNoStd then rootOfCrate "core" else rootOfCrate "std"
  let macroUseOfStd := (base.map (exportedMacros world)).getD []
  modify fun world => { world with crates := world.crates.push { crate with root, externs, macroUseOfStd, attributes, hasStd := crate.hasStd || !hasNoStd } }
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
  checkAttributes root 0 .crate [] attributes
  if isThere then discard (collectAll deep root .items 0 ((partsOf tree).filter (isA .Item)))
  let pending := (← get).pending.toList
  modify fun world => { world with pending := #[] }
  expandWhole (2 ^ 40) pending
  settleImports
  let world ← get
  let wrong := world.validated number firstImport firstInvocation firstImplementation
  modify fun world => world.complain wrong
  return number

end Rust.Names
