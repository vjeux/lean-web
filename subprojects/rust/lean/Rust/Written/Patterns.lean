import Rust.Written.Types

/-!
# Patterns as they are written (patterns)

"Patterns are used to match values against structures and to, optionally, bind variables to values inside these structures." (patterns.intro) Each name that a pattern binds becomes a variable of
the body, and one that stands for a constant or for something without fields is a path.
-/

namespace Rust.Written

open Grammar Grammar.Reference Lexer Syntax Names

/-- Bind a variable: "the identifier must be unique within the pattern" (patterns.ident.unique). Another alternative of an or-pattern binds the same one. -/
def bind (name : Ident) (isMut : Bool) (offset : Nat) : L LocalId := do
  let build ← getThe Build
  let isIt (own : Ident × LocalId) : Bool := own.1.name == name.name && own.1.mark == name.mark
  if build.bound.any isIt then wrong "patterns.ident.unique" offset
  let id ← match build.known.find? isIt with
    | some (_, id) => pure id
    | none => newVariable name isMut
  modify fun build => { build with bound := (name, id) :: build.bound }
  return id

/-- What a single name in a pattern stands for, if it can't be a variable: "path patterns take precedence over identifier patterns" (patterns.ident.precedent). -/
inductive NameIs where
  | variable
  | path (ref : Ref)
  /-- "Pattern bindings are allowed to shadow any name in scope with the following exceptions which are an error" (names.scopes.pattern-bindings.shadow). -/
  | taken

def nameIn (env : Env) (name : Ident) : L NameIs := do
  match ← resolve? env .value false [name] with
  | some (ref, 1) =>
    let world ← getThe World
    match ref with
    | .item id => match (world.items[id]!).kind with
      | .const => return .path ref
      | .static => return .taken
      | _ => return .variable
    | .ctor id =>
      let own := world.items[id]!
      let isUnit := match own.tree with
        | .node .EnumVariant _ => (part? .EnumVariantTuple own.tree).isNone
        | .node .StructStruct _ => true
        | _ => false
      return if isUnit then .path ref else .taken
    | .constParam .. => return .taken
    | _ => return .variable
  | _ => return .variable

/-- A path of values, `PathInExpression` or one with `<T>`: what its names tell. -/
def valuePath (go : Read) (env : Env) (space : Space) (tree : Node) : L Path := do
  match (below? .QualifiedPathInExpression tree) with
  | some own => qualified go env own
  | none =>
    let segments := segmentsIn 400 tree
    match ← resolve? env space (isGlobalPath tree) (segments.map (·.1)) with
    | some (.module _, _) | none => wrong (← missingRule env space (segments.head?.map (·.1))) (env.at tree)
    | some (ref, count) => finished go nested env ref count segments

/-- A `LiteralExpression`, behind a minus or without. -/
def literalIn (env : Env) (tree : Node) : L (LiteralType × LiteralValue) := do
  match tree.leaves.getLast? with
  | some (.token token _ _) =>
    match ← (ofChecked (literalOf token (← crateAt env).isLibrary) : M _) with
    | some own => return own
    | none => wrong "expr.literal.syntax" (env.at tree)
  | some (.fragment _ inside) =>
    match inside.leaves.getLast? with
    | some (.token token _ _) => match ← (ofChecked (literalOf token (← crateAt env).isLibrary) : M _) with
      | some own => return own
      | none => wrong "expr.literal.syntax" (env.at tree)
    | _ => wrong "expr.literal.syntax" (env.at tree)
  | none => wrong "expr.literal.syntax" (env.at tree)

/-- Whether a minus stands in front of a literal, here or in what a macro has matched. -/
def isNegative (tree : Node) : Bool :=
  match tree.leaves.head? with
  | some (.fragment _ inside) => (inside.leaves.head?).any (·.hasText "-")
  | some own => own.hasText "-"
  | none => false

section
variable (go : Read)

/-- "A bound is written as one of: a character, byte, integer, or float literal; a `-` followed by an integer or float literal; a path." (patterns.range.bound) -/
def boundIn (env : Env) (tree : Node) : L Expr := do
  let place := env.at tree
  match innerOf tree with
  | .node .LiteralPattern parts =>
    let (type, value) ← literalIn env (.node .LiteralPattern parts)
    let own : Expr := .mk place (.literal value type)
    return if isNegative tree then .mk place (.negate own) else own
  | other => return .mk place (.path (← valuePath go env .value other))

/-- "It may only be used in tuple, tuple struct, and slice patterns, and may only appear once as one of the elements in those patterns. It is also allowed in an identifier pattern for slice
patterns only." (patterns.rest.allowed-patterns) -/
def itemsIn (env : Env) (isSlice : Bool) (trees : List Node) : L (List Pat) := do
  let mut all := #[]
  let mut hasRest := false
  for tree in trees do
    let place := env.at tree
    let isRest := (below? .RestPattern tree).isSome
    let named := match below? .IdentifierPattern tree with
      | some own => if isSlice && ((inner own).getLast?).any fun last => (below? .RestPattern last).isSome then some own else none
      | none => none
    if (isRest || named.isSome) && hasRest then wrong "patterns.rest.allowed-patterns" place
    if isSlice then
      /- "RangeFromPattern cannot be used as a top-level pattern for subpatterns in slice patterns." (patterns.range.constraint-slice) `rustc` takes `[..1, _]`
      (`docs/spec-issues/rust-ranges-in-slice-patterns.md`). -/
      if (below? .RangeFromPattern tree).isSome then wrong "patterns.range.constraint-slice" place
      /- Not behind a name either: "within a slice, a range pattern without both lower and upper bound must be enclosed in parentheses" (patterns.slice.restriction). -/
      if (below? .IdentifierPattern tree).any fun own => ((inner own).getLast?).any fun last => (below? .RangeFromPattern last).isSome then wrong "patterns.slice.restriction" place
    match isRest, named with
    | true, _ =>
      hasRest := true
      all := all.push (.mk place .rest)
    | _, some own =>
      hasRest := true
      let some name := ident? own | wrong "patterns.ident.syntax" place
      let isMut := hasSign "mut" own
      let reference := if hasSign "ref" own then some isMut else none
      let id ← bind name (isMut && reference.isNone) place
      all := all.push (.mk place (.variable id reference (isMut && reference.isNone) (some (.mk place .rest))))
    | _, none => all := all.push (← go.pattern env tree)
  return all.toList

/-- "Or-patterns are patterns that match on one of two or more sub-patterns." (patterns.or) Each has to bind the same variables: "the pattern is considered ill-formed if … the same set of bindings
are not introduced in `p` and `q`" (patterns.constraints.pattern). -/
def alternativesIn (env : Env) (place : Nat) (trees : List Node) : L Pat := do
  let before ← getThe Build
  let mut all := #[]
  let mut first : List (Ident × LocalId) := []
  for tree in trees do
    modify fun build => { build with bound := before.bound, known := first ++ before.known }
    all := all.push (← go.pattern env tree)
    let build ← getThe Build
    let own := build.bound.take (build.bound.length - before.bound.length)
    if all.size == 1 then first := own
    else if own.length != first.length || own.any fun (_, id) => !first.any (·.2 == id) then wrong "patterns.constraints.pattern" place
  modify fun build => { build with bound := first ++ before.bound, known := before.known }
  return .mk place (.any all.toList)

/-- `x`, `ref mut x`, `x @ …` (patterns.ident), and a field of a struct pattern without a colon, which is the same: "It is a shorthand for `fieldname: fieldname`" (patterns.struct.binding-shorthand). -/
def identifierIn (env : Env) (tree : Node) : L Pat := do
  let place := env.at tree
  let some name := ident? tree | wrong "patterns.ident.syntax" place
  let isMut := hasSign "mut" tree
  let isRef := hasSign "ref" tree
  let below := ((inner tree).filter fun part => !isA .OuterAttribute part).getLast?
  match ← nameIn env name with
  /- "It is an error if `ref` or `ref mut` is specified and the identifier shadows a constant." (patterns.ident.constraint) -/
  | .path ref =>
    if isRef then wrong "patterns.ident.constraint" place
    if isMut || below.isSome then wrong "names.scopes.pattern-bindings.shadow" place
    return .mk place (.path (.resolved ref [.mk name none] []))
  | .taken => wrong "names.scopes.pattern-bindings.shadow" place
  | .variable =>
    let reference := if isRef then some isMut else none
    let id ← bind name (isMut && !isRef) place
    return .mk place (.variable id reference (isMut && !isRef) (← below.mapM (go.pattern env)))

/-- `Point { x, y: 0, .. }` (patterns.struct). -/
def structIn (env : Env) (tree : Node) : L Pat := do
  let place := env.at tree
  let path ← valuePath go env .type ((partsOf tree).headD tree)
  let elements := (part? .StructPatternElements tree).getD (.node .StructPatternElements [])
  let fields ← checkedOnes env .patternField (((part? .StructPatternFields elements).map (partsNamed .StructPatternField)).getD [])
  let fields ← fields.mapM fun field => do
    let at' := env.at field
    let plain := (partsOf field).filter fun part => !isA .OuterAttribute part
    if hasSign ":" field then
      return PatField.mk (← fieldName ((plain.head?).bind wordOf?) at') (← go.pattern env (plain.getLastD field))
    else
      let some name := ident? field | wrong "patterns.struct.syntax" at'
      return PatField.mk name (← identifierIn go env field)
  return .mk place (.struct path fields (part? .StructPatternEtCetera elements).isSome)

def rangeIn (env : Env) (tree : Node) : L Pat := do
  let place := env.at tree
  /- "Before the 2021 edition, range patterns with both a lower and upper bound may also be written using `...` in place of `..=`, with the same meaning." (patterns.range.edition2021) From then on it's
  "semantically invalid" (patterns.syntax), so that one that isn't compiled is none that's wrong. -/
  let sign := (partsOf tree).findSome? fun part => (wordOf? part).bind fun word => if word.hasText "..." then some word.mark else none
  if let some mark := sign then if ((← getThe World).editionOf mark env.module).isFrom .e2021 then wrong "patterns.range.edition2021" place
  let bounds ← (partsNamed .RangePatternBound tree).mapM (boundIn go env)
  return .mk place <| match tree, bounds with
    | .node .RangeExclusivePattern _, [from', to] => .range (some from') (some to) false
    | .node .RangeFromPattern _, [from'] => .range (some from') none true
    | .node .RangeToExclusivePattern _, [to] => .range none (some to) false
    | .node .RangeToInclusivePattern _, [to] => .range none (some to) true
    | _, [from', to] => .range (some from') (some to) true
    | _, _ => .wrong

/-- A pattern that a tree says. Macros may be invoked in "Patterns" (macro.invocation.pattern). -/
def patternIn (env : Env) (tree : Node) : L Pat := do
  let place := env.at tree
  match tree with
  | .leaf (.fragment _ inside) => go.pattern env inside
  | .node .Pattern _ => match inner tree with
    | [one] => go.pattern env one
    | all => alternativesIn go env place all
  | .node .LiteralPattern _ =>
    let (type, value) ← literalIn env tree
    return .mk place (.literal (isNegative tree) value type)
  | .node .IdentifierPattern _ => identifierIn go env tree
  | .node .WildcardPattern _ => return .mk place .wildcard
  | .node .RestPattern _ => wrong "patterns.rest.allowed-patterns" place
  | .node .ReferencePattern _ =>
    let own := Pat.mk place (.reference (hasSign "mut" tree) (← go.pattern env (innerOf tree)))
    /- "The grammar production for reference patterns has to match the token `&&` to match a reference to a reference because it is a token by itself, not two `&` tokens." (patterns.ref.ref-ref) -/
    return if hasSign "&&" tree then .mk place (.reference false own) else own
  | .node .StructPattern _ => structIn go env tree
  | .node .TupleStructPattern _ =>
    let path ← valuePath go env .value ((partsOf tree).headD tree)
    return .mk place (.tupleStruct path (← itemsIn go env false (((part? .TupleStructItems tree).map inner).getD [])))
  | .node .TuplePattern _ => return .mk place (.tuple (← itemsIn go env false (((part? .TuplePatternItems tree).map inner).getD [])))
  | .node .SlicePattern _ => return .mk place (.slice (← itemsIn go env true (((part? .SlicePatternItems tree).map inner).getD [])))
  | .node .PathPattern _ => return .mk place (.path (← valuePath go env .value tree))
  | .node .MacroInvocation _ =>
    let (path, words) := invocationOf tree
    match ← expand env path words place .Pattern with
    | .words all grammar env => go.pattern env (← readAs env grammar .Pattern all)
    | .builtin "include" _ _ => wrong "core::include" place
    | .builtin "compile_error" _ _ => wrong "core::compile_error" place
    /- Of the macros that the compiler has inside, those that give a literal can be one here: what they give is read as in the place of an expression. -/
    | .builtin .. =>
      match ← go.expr env (.node .Expression [.node .MacroInvocation (partsOf tree)]) with
      | .mk _ (.literal value type) => return .mk place (.literal false value type)
      | _ => wrong "macro.invocation.pattern" place
  | .node .BuiltinSyntax parts =>
    let grammar ← (grammarOfModule env.module : M Ready.Grammar)
    let words := ((part? .DelimTokenTree tree).map insideBrackets).getD []
    if parts.any fun part => (wordOf? part).any (·.hasText "deref") then return .mk place (.dereferenced (← go.pattern env (← readAs env grammar .Pattern words)))
    missing "macro.invocation.intro: k#" place
  | .node .RangeExclusivePattern _ | .node .RangeInclusivePattern _ | .node .RangeFromPattern _ | .node .RangeToExclusivePattern _ | .node .RangeToInclusivePattern _
  | .node .ObsoleteRangePattern _ => rangeIn go env tree
  | .node .GroupedPattern _ => go.pattern env (innerOf tree)
  | .node _ [one] => go.pattern env one
  | _ => wrong "patterns.syntax" place

/-- A whole pattern, and the variables that it binds. -/
def wholePattern (env : Env) (tree : Node) : L (Pat × List (Ident × LocalId)) := do
  let before ← getThe Build
  modify fun build => { build with bound := [], known := [] }
  let own ← go.pattern env tree
  let bound := (← getThe Build).bound
  modify fun build => { build with bound := before.bound, known := before.known }
  return (own, bound)
end

end Rust.Written
