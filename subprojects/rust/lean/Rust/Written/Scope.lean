import Rust.Written.Tree
import Rust.Names.Load

/-!
# What is in scope in a signature or a body (names.scopes)

"A scope is the region of source text where a named entity may be referenced with that name." (names.scopes.intro) Variables, labels, generic parameters and the items of blocks are looked for
from the inside out, and then come the module and its preludes.
-/

namespace Rust.Written

open Grammar Grammar.Reference Lexer Syntax Names

/-- What stands around a place in a body, from the inside out. -/
inductive Rib where
  /-- The variables that a pattern has bound. -/
  | variables (these : List (Ident × LocalId))
  /-- "A block expression … is … an anonymous namespace scope for items and variable declarations." (expr.block.intro) -/
  | block (module : ModId)
  /-- A macro that is defined here: what it has written looks for its variables from here on. -/
  | macro (id : MacroId)
  /-- A loop or a labeled block. `hasValue`: "only `loop` and labeled block expressions support evaluation to non-trivial values" (expr.loop.explicit-result). -/
  | label (name : Option Ident) (id : LabelId) (isLoop hasValue : Bool)
  /-- A `try` block of the library, which `?` leaves (try_blocks). -/
  | attempt (id : LabelId)
  /-- The condition of a `while` loop: a `break` in it has to say with a label what it leaves (`docs/spec-issues/rust-break-in-a-condition.md`). -/
  | condition
  /-- A closure or an async block, which `break` can't leave. -/
  | function (isAsync : Bool)
  /-- What is computed when the program is compiled, where neither variables nor labels are in scope. -/
  | constant
  deriving Inhabited

/-- What becomes of an `impl Trait` in a type (type.impl-trait). -/
inductive Impls where
  /-- "An anonymous type parameter" (type.impl-trait.param), in the type of a parameter. -/
  | param
  /-- "An abstract return type" (type.impl-trait.return). -/
  | opaque
  | forbidden
  deriving Inhabited, BEq

/-- Where an expression stands: "outer attributes before an expression are allowed only in a few specific cases" (expr.attr.restriction). -/
inductive Spot where
  | nowhere
  /-- "Before an expression used as a statement." Attributes of tools need its semicolon (`docs/spec-issues/rust-attributes-of-expressions.md`). -/
  | statement (hasSemicolon : Bool)
  /-- "Elements of array expressions, tuple expressions, call expressions, and tuple-style struct expressions." -/
  | element
  /-- "The tail expression of block expressions." -/
  | tail
  /-- What a method is called on. -/
  | receiver
  /-- In front of a range or a binary operator expression, wherever that stands. -/
  | operator
  deriving Inhabited, BEq

/-- Where something stands. -/
structure Env where
  /-- The block or the module, and the module that the item stands in, around which its own blocks are. -/
  module : ModId
  base : ModId
  scope : ScopeId
  ribs : List Rib := []
  /-- The type parameters and the constant ones by their names, and the lifetimes. -/
  generics : List (Ident × Ref) := []
  lifetimes : List (String × Nat) := []
  /-- The lifetimes that each `for<…>` around has bound, the innermost first. -/
  binders : List (List String) := []
  /-- What `Self` is. -/
  self? : Option Ref := none
  /-- In an expression that a type needs, or in a discriminant: the rule by which no generic parameter can be named there, and the lifetimes that are in scope around it. -/
  operation : Option String := none
  hiddenLives : List String := []
  /-- How many generic parameters are those of what the item belongs to. -/
  before : Nat := 0
  /-- The number of the generic parameter whose default it is: only those in front of it can be named there (`docs/spec-issues/rust-defaults-of-generic-parameters.md`). -/
  defaultOf : Option Nat := none
  /-- Whether it's the signature of an item, where "the inferred type cannot be used" (type.inferred.constraint). -/
  isSignature : Bool := false
  /-- Whether it's in the bounds of an `impl Trait`, where another one can only stand for an associated type. -/
  isInImpl : Bool := false
  /-- The item whose parameters these are. -/
  owner : Option ItemId := none
  impls : Impls := .forbidden
  /-- Whether it's in the body of a function, and in that of an async one. -/
  isFunction : Bool := false
  isAsync : Bool := false
  /-- Whether it's in the body of a naked function: "the `naked_asm!` macro is only allowed in naked functions" (asm.scope.naked_asm). -/
  isNaked : Bool := false
  /-- Where the expression at hand stands. What is in it stands nowhere that attributes may be, until somebody says so. -/
  spot : Spot := .nowhere
  /-- Whether it's in an `unsafe` block or function is for the types to ask; here is the expansion that it's from, how many macros have written it, and the place of the outermost one. -/
  expansion : Nat := 0
  depth : Nat := 0
  outer : Option Nat := none
  deriving Inhabited

/-- What a signature or a body gathers while it's read. -/
structure Build where
  variables : Array Variable := #[]
  labels : Nat := 0
  /-- The parameters that stand for an `impl Trait`. `first` is the number of the first of them. -/
  anonymous : Array GenericParam := #[]
  first : Nat := 0
  opaques : Array (List Bound) := #[]
  /-- The variables that the pattern at hand has bound, and those that it has to bind again, for another alternative has. -/
  bound : List (Ident × LocalId) := []
  known : List (Ident × LocalId) := []
  deriving Inhabited

/-- To read a signature or a body. -/
abbrev L := StateT Build M

/-- The place of a tree, or that of the macro that has written it. -/
def Env.at (env : Env) (tree : Node) : Nat := env.outer.getD (offsetOf tree)

def wrong {α : Type} (rule : String) (offset : Nat) : L α := (refuse rule offset : M α)

def missing {α : Type} (rule : String) (offset : Nat) : L α := (ofChecked (.unsupported rule ⟨0, offset⟩) : M α)

def crateAt (env : Env) : L Crate := return (← getThe World).crateAt env.module

/-- A new variable. -/
def newVariable (name : Ident) (isMut : Bool) : L LocalId :=
  modifyGet fun build => (build.variables.size, { build with variables := build.variables.push { name, isMut } })

/-- The name of a field as a program has it. "Tuple indices are compared with the literal token directly. Tuple indices start with `0` and each successive index increments the value by `1` as a decimal
value. Thus, only decimal values will match, and the value must not have any extra `0` prefix characters." (lex.token.literal.int.tuple-field.eq) So a number that is written in another way is the name
of no field. -/
def fieldName (word : Option Word) (place : Nat) : L Ident := do
  if let some own := word.bind Word.ident? then return own
  let text := (word.map Word.text).getD ""
  if let some (.token token _ _) := word then
    if token.is == .INTEGER_LITERAL && text != toString (numberOf 10 text.toList) then wrong "lex.token.literal.int.tuple-field.eq" place
  return { name := text, offset := place }

def newLabel : L LabelId := modifyGet fun build => (build.labels, { build with labels := build.labels + 1 })

/-- Whether a word of a macro is meant that is defined here: then it looks on as it did in the definition. "Macros by example have mixed-site hygiene. This means that loop labels, block labels, and local variables are looked up at the macro definition
site" (macro.decl.hygiene.intro). -/
def atDefinition (world : World) (id : MacroId) (name : Ident) : Ident :=
  let mark := world.marks[name.mark]!
  if name.mark != 0 && mark.source == id then { name with mark := mark.before } else name

/-- The expansion of a `macro` of the library that a word is from, all of whose names are looked up where it's defined, and 0 for none. What it defines in a block only it can name there. -/
def opaqueOf (world : World) (mark : Nat) : Nat := go world.marks.size mark
where
  go : Nat → Nat → Nat
    | 0, _ => 0
    | most + 1, mark =>
      if mark == 0 then 0
      else
        let own := world.marks[mark]!
        if (world.macros[own.source]!).isOpaque then mark else go most own.before

/-- What a block has under a name. -/
def inBlock (world : World) (module : ModId) (space : Space) (name : Ident) : Option Binding :=
  match world.lookupIn module space name.name with
  | .yes own =>
    let mark := match own.use, own.res with
      | some id, _ => (world.imports[id]!).mark
      | _, .item id | _, .ctor id => (world.items[id]!).name.mark
      | _, _ => 0
    if opaqueOf world mark == opaqueOf world name.mark then some own else none
  | _ => none

/-- What a look for a variable gives. -/
inductive Sighted where
  | variable (id : LocalId)
  /-- Something else has this name, or nobody. -/
  | no
  /-- It's there, and a rule says that it can't be used from here. -/
  | forbidden (rule : String)

/-- "Labels and local variables defined in macro expansion are not shared between invocations" (macro.decl.hygiene.intro), for each expansion has marks of its own. The variable that a name refers to: the
innermost one, unless a block in between has an item that is called so. "Local variable scopes do not extend into item declarations."
(names.scopes.pattern-bindings.items) -/
def variable? (world : World) : List Rib → (behind : Bool) → Ident → Sighted
  | [], _, _ => .no
  | rib :: ribs, behind, name =>
    match rib with
    | .variables these => match these.find? fun (own, _) => own.name == name.name && own.mark == name.mark with
      /- "A const context … can only refer to" constants: no variable has its value yet. -/
      | some (_, id) => if behind then .forbidden "const-eval.const-expr.path-item" else .variable id
      | none => variable? world ribs behind name
    | .block module => if (inBlock world module .value name).isSome then .no else variable? world ribs behind name
    | .macro id => variable? world ribs behind (atDefinition world id name)
    | .constant => variable? world ribs true name
    | .label .. | .attempt _ | .condition | .function _ => variable? world ribs behind name

/-- The loop or block that a label names: "references to a label refer to the closest definition" (names.scopes.loop-label.shadow). "The scope does not extend into items, closures, async blocks,
const arguments, const contexts" (names.scopes.loop-label.scope). -/
def label? (world : World) : List Rib → Ident → Option (LabelId × Bool × Bool)
  | [], _ => none
  | rib :: ribs, name =>
    match rib with
    | .label (some own) id isLoop hasValue => if own.name == name.name && own.mark == name.mark then some (id, isLoop, hasValue) else label? world ribs name
    | .macro id => label? world ribs (atDefinition world id name)
    | .function _ | .constant => none
    | _ => label? world ribs name

/-- The innermost loop, for a `break` or a `continue` without a label, or the rule by which there is none: "`break` expressions within a labeled block expression must have a label"
(expr.loop.block-labels.break). -/
def loop? : List Rib → Except String (LabelId × Bool)
  | [] => .error "expr.loop.break.value"
  | .label _ id true hasValue :: _ => .ok (id, hasValue)
  | .label _ _ false _ :: _ => .error "expr.loop.block-labels.break"
  | .condition :: _ => .error "expr.loop.break.label"
  | .function _ :: _ | .constant :: _ => .error "expr.loop.break.value"
  | _ :: ribs => loop? ribs

/-- Whether a `return` may stand here: it goes back to who has called the function, the closure or the async block that it stands in (expr.return.behavior). -/
def Env.canReturn (env : Env) : Bool := go env.ribs
where
  go : List Rib → Bool
    | [] => env.isFunction
    | .function _ :: _ => true
    | .constant :: _ => false
    | _ :: ribs => go ribs

/-- Whether an `await` may stand here: "await expressions are legal only within an async context" (expr.await.allowed-positions). -/
def Env.isInAsync (env : Env) : Bool := go env.ribs
where
  go : List Rib → Bool
    | [] => env.isAsync
    | .function isAsync :: _ => isAsync
    | .constant :: _ => false
    | _ :: ribs => go ribs

/-- What the blocks of an item have under a name, from the inside out. -/
def inBlocks (world : World) (space : Space) (name : Ident) (base : ModId) : (most : Nat) → ModId → Option Binding
  | 0, _ => none
  | most + 1, module =>
    if module == base then none
    else match inBlock world module space name with
      | some own => some own
      | none => match (world.modules[module]!).parent with
        | some around => inBlocks world space name base most around
        | none => none

def refOf? : Res → Option Ref
  | .module id => some (.module id)
  | .item id => some (.item id)
  | .ctor id => some (.ctor id)
  | .primitive name => some (.primitive name)
  | _ => none

/-- What the first name of a path refers to: an item of the blocks around, a generic parameter, or what the module has under it. "`Self` … is in scope in the same way as a generic type
parameter" (names.scopes.self.def-scope). -/
def head? (world : World) (env : Env) (space : Space) (name : Ident) : Found (Ref ⊕ Binding) :=
  let (module, scope) := world.siteOf name.mark env.module env.scope
  let further (module : ModId) (scope : ScopeId) : Found (Ref ⊕ Binding) :=
    match world.followHead space (fun _ => true) world.modules.size module scope { name with mark := 0 } with
    | .yes own => .yes (.inr own)
    | .no => .no
    | .wait => .wait
  if name.name == "Self" && !name.isRaw then
    match space, env.self? with
    | .type, some own => .yes (.inl own)
    | .value, some (.selfOf item) => .yes (.inl (.selfCtor item))
    | _, _ => .no
  else match inBlocks world space name env.base world.modules.size env.module with
    | some own => .yes (.inr own)
    | none =>
      let isOfSpace : Ref → Bool
        | .constParam .. => space == .value
        | _ => space == .type
      match env.generics.find? fun (own, ref) => own.name == name.name && isOfSpace ref && opaqueOf world own.mark == opaqueOf world name.mark with
      | some (_, ref) => .yes (.inl ref)
      | none => if module != env.module then further module scope else further env.base env.scope

/-- What a path refers to, and how many of its names were needed to tell: the others wait for types. Where modules are called like primitive types, and a path that begins with such a name leads to
nothing in them, or only to the module, the type is meant (`docs/spec-issues/rust-modules-named-like-primitive-types.md`). -/
def resolve? (env : Env) (space : Space) (isGlobal : Bool) (names : List Ident) : L (Option (Ref × Nat)) := do
  let found ← first?
  match found, names with
  | some (.module _, _), name :: _ | none, name :: _ =>
    return if primitives.contains name.name && !name.isRaw && !isGlobal && (space == .type || 1 < names.length) then some (.primitive name.name, 1) else found
  | _, _ => return found
where
  first? : L (Option (Ref × Nat)) := do
  (settleImports : M Unit)
  let world ← getThe World
  let count := names.length
  let done (found : Found Followed) : L (Option (Ref × Nat)) := do
    match found with
    | .yes (binding, rest, wrong) =>
      (modify fun world => world.complain wrong : M Unit)
      return (refOf? binding.res).map fun ref => (ref, count - rest.length)
    | _ => return none
  match names with
  | [] => return none
  | first :: rest =>
    let isLed := isGlobal || first.name == "$crate" || ["crate", "self", "super"].any first.isWord
    if isLed then done (world.followPath env.module env.scope { isGlobal, names } space)
    else match head? world env (if rest.isEmpty then space else .type) first with
      | .yes (.inl ref) =>
        if let some rule := env.operation then match ref with
          | .typeParam .. | .constParam .. => wrong rule first.offset
          | _ => pure ()
        if let some most := env.defaultOf then match ref with
          | .typeParam index _ | .constParam index _ => if most ≤ index then wrong "items.generics.syntax" first.offset
          | .selfOf _ => wrong "items.generics.syntax" first.offset
          | _ => pure ()
        return some (ref, 1)
      | .yes (.inr own) => done (world.goOn env.module space own rest (if own.isAmbiguous then [("names.resolution.expansion.imports.ambiguity.glob-vs-glob", first.offset)] else []))
      | _ => return none

/-- The rule by which a name isn't there: a block around has it, for a variable or a generic parameter of the function that an item can't name, or nothing has it. -/
def missingRule (env : Env) (space : Space) (name : Option Ident) : L String := do
  let world ← getThe World
  let name := (name.map (·.name)).getD ""
  let isHidden (own : Module) : Option String :=
    /- "Local variable scopes do not extend into item declarations." "It is an error for items declared inside a function to refer to a generic parameter from their outer scope." -/
    if own.hiddenParameters.contains name then some "names.scopes.generic-parameters.inner-items"
    else if space == .value && own.hiddenVariables.contains name then some "names.scopes.pattern-bindings.items"
    else none
  let rec go : Nat → ModId → Option String
    | 0, _ => none
    | most + 1, module =>
      let own := world.modules[module]!
      if own.isBlock then (isHidden own).or (own.parent.bind (go most)) else none
  return (go world.modules.size env.base).getD "names.scopes.intro"

/-- A path into the library, such as `core::iter::Iterator::next`: "`IntoIterator`, `Iterator`, and `Option` are always the standard library items here, not whatever those names resolve to in the
current scope" (expr.loop.for.lang-items). -/
def libraryPath? (world : World) (space : Space) (names : List String) : Option (Ref × Nat) := do
  let crate ← world.crates.find? (·.name == "core")
  match world.goOn crate.root space { res := .module crate.root, vis := .everyone } (names.map fun name => { name }) [] with
  | .yes (binding, rest, _) => return (← refOf? binding.res, names.length - rest.length)
  | _ => none

def libraryPath (space : Space) (names : List String) (offset : Nat) : L Path := do
  match libraryPath? (← getThe World) space names with
  | some (ref, count) =>
    let segments := names.map fun name => Segment.mk { name } none
    return .resolved ref (segments.take count) (segments.drop count)
  | none => missing s!"core::{"::".intercalate names}" offset

def libraryItem (names : List String) (offset : Nat) : L ItemId := do
  match libraryPath? (← getThe World) .type names with
  | some (.item id, count) => if count == names.length then return id else missing s!"core::{"::".intercalate names}" offset
  | _ => missing s!"core::{"::".intercalate names}" offset

/-- The lifetime that a name stands for: one that a `for<…>` has bound, or a parameter. -/
def lifetime? (env : Env) (name : String) : Option Life :=
  let rec inBinders (depth : Nat) : List (List String) → Option Life
    | [] => none
    | own :: rest => match own.findIdx? (· == name) with
      | some index => some (.bound depth index name)
      | none => inBinders (depth + 1) rest
  (inBinders 0 env.binders).or ((env.lifetimes.lookup name).map fun index => .param index name)

/-- A `Lifetime` node. -/
def lifeOf (env : Env) (tree : Node) : L Life := do
  match tree.leaves with
  | word :: _ =>
    let name := word.text
    if name == "'static" then return .static
    if name == "'_" then return .placeholder
    let name := (word.ident?.map (·.name)).getD name
    match lifetime? env name with
    | some own => return own
    | none =>
      /- "Constant and static items and const contexts only ever allow `'static` lifetime references, so no other lifetime may be in scope within them." (names.scopes.lifetimes.generic) -/
      if env.hiddenLives.contains name then
        wrong (if env.operation == some "items.enum.discriminant.restrictions.generics" then "items.enum.discriminant.restrictions.generics" else "names.scopes.lifetimes.generic") (env.at tree)
      /- "Lifetime parameters are declared in a GenericParams list and higher-ranked trait bounds." (names.scopes.lifetimes.intro) -/
      wrong "names.scopes.lifetimes.intro" (env.at tree)
  | [] => return .elided

end Rust.Written
