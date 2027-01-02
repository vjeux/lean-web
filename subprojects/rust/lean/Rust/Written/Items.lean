import Rust.Written.Builtin

/-!
# Signatures and bodies of items (items)

"An item is a component of a crate." (items.intro) Each is read when somebody asks for it: its generic parameters, what its signature says, and its body.
-/

namespace Rust.Written

open Grammar Grammar.Reference Lexer Syntax Names

/-- An expression that a tree says. -/
def exprIn (go : Read) (env : Env) (tree : Node) : L Expr := do
  let spot := env.spot
  if !(← isCompiled env spot true tree) then return .mk (env.at tree) .absent
  let spot := if isGrouped tree then .nowhere else spot
  let env := { env with spot := .nowhere }
  let tree := unwrappedExpr tree
  let place := env.at tree
  let some n := nameOf tree | wrong "expr.syntax" place
  let node (is : ExprIs) : L Expr := return .mk place is
  let first := innerOf tree
  let second := (inner tree).getLastD tree
  match n with
  | .LiteralExpression =>
    let (type, value) ← literalIn env tree
    node (.literal value type)
  | .PathExpression | .PathInExpression | .QualifiedPathInExpression => pathIn go env tree
  | .BorrowExpression => borrowIn go env tree
  | .DereferenceExpression => node (.dereference (← go.expr env first))
  | .TryPropagationExpression => tryOf env (← go.expr env first) place
  | .NegationExpression =>
    let value ← go.expr env first
    node (if hasSign "-" tree then .negate value else .not value)
  | .ArithmeticOrLogicalExpression | .ComparisonExpression =>
    match (signsIn tree).findSome? (fun sign => operatorOf.lookup sign) with
    | some op => node (.binary op (← go.expr env first) (← go.expr env second))
    | none => wrong "expr.operator.syntax" place
  | .LazyBooleanExpression => node (.lazy (hasSign "&&" tree) (← go.expr env first) (← go.expr env second))
  | .TypeCastExpression => node (.cast (← go.expr env first) (← go.type env second))
  | .AssignmentExpression => assignIn go env first second place
  | .CompoundAssignmentExpression =>
    match (signsIn tree).findSome? fun sign => operatorOf.lookup (sign.dropEnd 1).copy with
    | some op =>
      /- "Attempting to use a value expression is a compiler error rather than promoting it to a temporary." (expr.compound-assign.no-value) -/
      if isDestructuring first && !isA .CallExpression (unwrappedExpr first) then wrong "expr.compound-assign.no-value" place
      let target ← go.expr env first
      if !isPlace (← getThe World) target && !(target.is matches .path _ | .wrong) then wrong "expr.compound-assign.no-value" place
      node (.assignWith op target (← go.expr env second))
    | none => wrong "expr.operator.syntax" place
  | .ArrayExpression =>
    match part? .ArrayElements tree with
    | some elements =>
      if hasSign ";" elements then
        /- "The expression after the `;` is called the length operand." (expr.array.length-operand) -/
        match inner elements with
        | [item, length] => node (.repeated (← go.expr env item) (← constOf go nested { env with lifetimes := [] } length))
        | _ => wrong "expr.array.syntax" place
      else node (.array (← listIn go env (some elements)))
    | none => node (.array [])
  | .TupleExpression => node (.tuple (← listIn go env (part? .TupleElements tree)))
  | .AwaitExpression =>
    if !env.isInAsync then wrong "expr.await.allowed-positions" place
    node (.await (← go.expr env first))
  | .IndexExpression => node (.index (← go.expr env first) (← go.expr env second))
  | .TupleIndexingExpression | .FieldExpression =>
    node (.field (← go.expr env first) (← fieldName (((partsOf tree).getLast?).bind wordOf?) place))
  | .StructExpression =>
    /- `..` without a value is for a destructuring assignment only (`docs/spec-issues/rust-rest-in-a-struct-assignment.md`). -/
    if ((part? .StructBase tree).or ((part? .StructExprFields tree).bind (part? .StructBase))).any fun base => (inner base).isEmpty then wrong "expr.struct.syntax" place
    let path ← structPathIn go env tree
    let fields ← (← fieldsIn env tree).mapM fun (name, tree, isShort) => return ExprField.mk name (← if isShort then shorthand env name (env.at tree) else go.expr env tree)
    let base ← match (part? .StructBase tree).or ((part? .StructExprFields tree).bind (part? .StructBase)) with
      | some own => pure (Base.of (← go.expr env (innerOf own)))
      | none => pure .none
    node (.struct path fields base)
  | .CallExpression => node (.call (← go.expr env first) (← listIn go env (part? .CallParams tree)))
  | .MethodCallExpression =>
    let some segment := part? .PathExprSegment tree | wrong "expr.method.syntax" place
    let (name, args) := ((segmentsIn 8 segment).head?).getD ({ name := "_" }, none)
    let args ← args.mapM (argsOf go nested env)
    node (.method (← go.expr { env with spot := .receiver } first) (.mk name args) (← listIn go env (part? .CallParams tree)))
  | .ClosureExpression => closureIn go env tree
  | .AsyncBlockExpression => node (.async (hasSign "move" tree) (← go.block { env with ribs := .function true :: env.ribs } second))
  /- "Const blocks have the ability to reference generic parameters in scope" (expr.block.const.generic-params), and no variables. -/
  | .ConstBlockExpression => node (.constant (← go.block { env with ribs := .constant :: env.ribs } first))
  | .UnsafeBlockExpression => blockIn go env none true first
  /- No production has one (expr.syntax): it's read for what isn't compiled (`docs/spec-issues/rust-what-is-not-compiled.md`). -/
  | .TryBlockExpression =>
    if !(← crateAt env).isLibrary && !(← getThe World).isOfLibrary (markOf tree) then wrong "expr.syntax" place
    attemptIn go env tree
  | .BlockExpression | .BlockExpressionNoInnerAttributes => blockIn go env none false tree
  | .LoopExpression => loopIn go env tree
  | .IfExpression => ifIn go env tree
  | .MatchExpression => matchIn go env tree
  | .BreakExpression => jumpIn go env true tree
  | .ContinueExpression => jumpIn go env false tree
  | .ReturnExpression =>
    if !env.canReturn then wrong "expr.return.behavior" place
    node (.return (← ((inner tree).head?).mapM (go.expr env)))
  /- "They may only appear in the left-hand side of an assignment." (expr.placeholder.lhs-assignment-only) -/
  | .UnderscoreExpression => wrong "expr.placeholder.lhs-assignment-only" place
  | .RangeExpr | .RangeFromExpr | .RangeToExpr | .RangeFullExpr | .RangeInclusiveExpr | .RangeToInclusiveExpr => rangeOf go env n (inner tree) place
  | .MacroInvocation => macroIn go env spot tree
  | .BuiltinSyntax => syntaxIn go env tree
  | .Statement => go.expr { env with spot } first
  | _ => missing s!"expr.syntax: {(reprStr n).splitOn "." |>.getLastD ""}" place

/-- All that reads a tree, so many levels deep. -/
def reading : (most : Nat) → Read
  | 0 =>
    let rule := "attributes.limits.recursion_limit.intro"
    { type := fun env tree => wrong rule (env.at tree), pattern := fun env tree => wrong rule (env.at tree), expr := fun env tree => wrong rule (env.at tree), block := fun env tree => wrong rule (env.at tree) }
  | most + 1 =>
    let go := reading most
    { type := typeIn go, pattern := patternIn go, expr := exprIn go, block := blockOf go }

/-- Deeper than any program that the parser reads. -/
def read' : Read := reading 100000

/-- A field of a struct, a variant or a union. -/
structure Field where
  name : Ident
  vis : Vis
  type : Ty
  deriving Inhabited

/-- How the fields of a variant or a struct are written. -/
inductive Shape where
  | struct
  | tuple
  | unit
  deriving Inhabited, BEq, Repr

structure Variant where
  item : ItemId
  shape : Shape
  fields : Array Field
  /-- "The discriminant of a variant may be explicitly set by following the variant name with `=` and a constant expression" (items.enum.discriminant.explicit). -/
  discriminant : Option Const := none
  deriving Inhabited

/-- What the signature of an item says. -/
inductive Declared where
  | function (generics : Generics) (own : Signature)
  /-- A struct or a union with its one variant, or an enum. -/
  | data (generics : Generics) (variants : Array Variant)
  | const (generics : Generics) (type : Ty)
  | static (type : Ty) (isMut : Bool)
  /-- A type alias, or an associated type with its bounds. -/
  | alias (generics : Generics) (type : Option Ty) (bounds : List Bound)
  | trait (generics : Generics) (supertraits : List Bound) (isUnsafe isAuto : Bool)
  | impl (generics : Generics) (isNegative isUnsafe isConst : Bool) (trait : Option Bound) (type : Ty)
  /-- An expression that a type needs. -/
  | anonymous
  | none
  deriving Inhabited

/-- The generic parameters in the tree of an item, as far as they are compiled. -/
def genericParams (tree : Node) : List Node := ((part? .GenericParams tree).map (partsNamed .GenericParam)).getD []

def nameOfParam (param : Node) : Ident :=
  match innerOf param with
  | .node .LifetimeParam parts => (((parts.flatMap fun part => part.leaves).head?).bind Word.ident?).getD { name := "_" }
  | own => (ident? own).getD { name := "_" }

/-- "A generic parameter … is in scope … within the item it is declared on", with those of its trait or implementation in front (names.scopes.generic-parameters). -/
def envOf : (most : Nat) → ItemId → L (Env × Nat)
  | 0, _ => wrong "attributes.limits.recursion_limit.intro" 0
  | most + 1, id => do
    let world ← getThe World
    let item := world.items[id]!
    let plain : Env := { module := item.parent, base := item.parent, scope := item.scope }
    let (around, before) ← match item.owner with
      | some owner => envOf most owner
      | none => pure (plain, 0)
    if item.kind == .anonymous then
      let base := match item.vis with
        | .within base => base
        | .everyone => item.parent
      let isOfVariant := item.owner.any fun owner => (world.items[owner]!).kind == .variant
      let operation := if isOfVariant then "items.enum.discriminant.restrictions.generics" else "items.generics.const.standalone"
      let hiddenLives := around.lifetimes.map fun (name, _) => name
      let around := { around with module := item.parent, base, scope := item.scope, lifetimes := [], hiddenLives }
      return ({ around with isFunction := false, isAsync := false, operation := some operation, owner := item.owner }, before)
    let env := { around with module := item.parent, base := item.parent, scope := item.scope, owner := some id }
    let isTrait := match item.kind with
      | .trait _ | .traitAlias => true
      | _ => false
    /- "All traits define an implicit type parameter `Self`" (items.traits.self-param). "The implicit `Self` type in the definition of a struct, enum, union, trait, or implementation is treated
    similarly to a generic parameter" (names.scopes.self.def-scope). -/
    let (env, before) := if isTrait then ({ env with self? := some (.typeParam 0 "Self") }, 1) else match item.kind with
      | .struct | .union | .enum _ | .impl => ({ env with self? := some (.selfOf id) }, before)
      | _ => (env, before)
    let params := genericParams item.tree
    let names := params.mapIdx fun i param => (nameOfParam param, before + i, nameOf (innerOf param))
    let generics := names.filterMap fun (name, i, kind) => match kind with
      | some .TypeParam => some (name, Ref.typeParam i name.name)
      | some .ConstParam => some (name, .constParam i name.name)
      | _ => none
    let lifetimes := names.filterMap fun (name, i, kind) => if kind == some .LifetimeParam then some (name.name, i) else none
    return ({ env with generics := generics ++ env.generics, lifetimes := lifetimes ++ env.lifetimes, before }, before + params.length)

section
variable (go : Read)

/-- The generic parameters of an item and its `where` clauses (items.generics). `before` are those around it. -/
def genericsIn (env : Env) (tree : Node) (before : Nat) : L Generics := do
  let params ← (← checkedOnes env .generic (genericParams tree)).mapIdxM fun i param => do
    let own := innerOf param
    let inDefault := { env with defaultOf := some (before + i) }
    let name := nameOfParam param
    match own with
    | .node .LifetimeParam _ =>
      let bounds ← (((part? .LifetimeBounds own).map (partsNamed .Lifetime)).getD []).mapM fun life => return Bound.life (← lifeOf env life)
      return { name, is := .life, bounds }
    | .node .ConstParam _ =>
      let parts := inner own
      let some type := parts.head? | wrong "items.generics.syntax" (env.at param)
      let value := if hasSign "=" own then (partsOf own).getLast? else none
      let default ← value.mapM fun value => return Arg.const (← constOf go nested { inDefault with lifetimes := [] } (if hasSign "-" own then .node .GenericArgsConst ((partsOf own).drop ((partsOf own).length - 2)) else value))
      return { name, is := .const (← go.type env type), default }
    | _ =>
      let default ← if hasSign "=" own then ((inner own).getLast?).mapM fun type => return Arg.type (← go.type inDefault type) else pure none
      let bounds ← boundsOf go nested env (part? .Bounds own)
      checkBounds env (env.at param) .parameter bounds
      return { name, is := .type, default, bounds }
  let clauses := (partsNamed .WhereClause tree).flatMap (partsNamed .WhereClauseItem)
  let wheres ← clauses.mapM fun clause => do
    match innerOf clause with
    | .node .LifetimeWhereClauseItem parts =>
      let own : Node := .node .LifetimeWhereClauseItem parts
      return Where.life (← lifeOf env (innerOf own)) (← (((part? .LifetimeBounds own).map (partsNamed .Lifetime)).getD []).mapM (lifeOf env))
    | own =>
      let names ← bindersOf env (part? .ForLifetimes own)
      let inside := { env with binders := names :: env.binders }
      let some type := (inner own).find? fun part => !isA .ForLifetimes part && !isA .Bounds part | wrong "items.generics.where.syntax" (env.at clause)
      let type ← go.type inside type
      let bounds ← boundsOf go nested inside (part? .Bounds own)
      let isOwnParam := match type with
        | .path (.resolved (.typeParam index _) _ []) => decide (before ≤ index)
        | _ => false
      checkBounds env (env.at clause) (if isOwnParam then .parameter else .other) bounds
      return Where.type names type bounds
  return { before, params := params.toArray, wheres }

/-- The first parameter of a method, if it's `self` (items.fn.params.self-pat). -/
def selfParam? (tree : Node) : Option Node := (part? .FunctionParameters tree).bind (part? .SelfParam)

/-- The other parameters that are compiled. -/
def functionParams (tree : Node) : List Node := ((part? .FunctionParameters tree).map (partsNamed .FunctionParam)).getD []

/-- What a function's signature says (items.fn). -/
def signatureIn (env : Env) (tree : Node) (before : Nat) (isForeign : Option String) : L (Generics × Signature) := do
  let qualifiers := (part? .FunctionQualifiers tree).getD tree
  let safety := part? .ItemSafety qualifiers
  let generics ← genericsIn go env tree before
  modify fun build => { build with first := before + generics.params.size }
  let inside := { env with impls := if isForeign.isSome then .forbidden else .param }
  let self' : Ty := .path (.resolved (env.self?.getD (.typeParam 0 "Self")) [.mk { name := "Self" } none] [])
  let (selfKind, selfType) ← match selfParam? tree with
    | none => pure (none, [])
    | some own =>
      if (env.self?).isNone then wrong "items.fn.params.self-restriction" (env.at own)
      match part? .TypedSelf own, part? .ShorthandSelf own with
      | some own, _ => pure (some SelfParam.typed, [← go.type inside (innerOf own)])
      | _, some own =>
        if hasSign "&" own then
          let life ← match part? .Lifetime own with
            | some life => lifeOf env life
            | none => pure .elided
          pure (some (SelfParam.reference life (hasSign "mut" own)), [Ty.reference life (hasSign "mut" own) self'])
        else pure (some SelfParam.value, [self'])
      | _, _ => wrong "items.fn.syntax" (env.at own)
  let isBodied := (inner tree).any fun part => match part with
    | .leaf (.fragment n _) => n == .BlockExpression
    | own => isA .BlockExpression own
  let params ← (functionParams tree).filterM fun param =>
    return (← checkedAt env (if !isBodied && (hasSign "..." param || (part? .FunctionParamPattern param).any (hasSign "...")) then .variadic else .param) param).isSome
  if let some own := selfParam? tree then discard (checkedAt env .param own)
  let isVariadic (param : Node) : Bool := hasSign "..." param || ((part? .FunctionParamPattern param).any (hasSign "..."))
  let types ← (params.filter (!isVariadic ·)).mapM fun param => do
    match part? .FunctionParamPattern param with
    | some own => go.type inside ((inner own).getLastD own)
    | none => go.type inside ((inner param).getLastD param)
  let result ← match part? .FunctionReturnType tree with
    | some own => go.type { env with impls := .opaque } (innerOf own)
    | none => pure (.tuple [])
  let build ← getThe Build
  let signature : Signature :=
    { isConst := hasSign "const" qualifiers, isAsync := hasSign "async" qualifiers, isUnsafe := safety.any (hasSign "unsafe"), isSafe := safety.any (hasSign "safe"),
      abi := isForeign.getD (abiIn qualifiers), selfParam := selfKind, params := selfType ++ types, isVariadic := params.any isVariadic, result, opaques := build.opaques }
  return ({ generics with params := generics.params ++ build.anonymous }, signature)

/-- The fields of a struct, a variant or a union: tuple fields are called by their numbers. -/
def fieldsOfData (env : Env) (tree : Node) (around : List Attribute) : L (Shape × Array Field) := do
  let names := (part? .StructFields tree).or ((part? .EnumVariantStruct tree).bind (part? .StructFields))
  let numbers := (part? .TupleFields tree).or ((part? .EnumVariantTuple tree).bind (part? .TupleFields))
  match names, numbers with
  | some own, _ =>
    let fields ← (← checkedOnes env .field (partsNamed .StructField own) around).mapM fun field => do
      let vis ← (visOf env.module env.scope (part? .Visibility field) : M Vis)
      return { name := (ident? field).getD { name := "_" }, vis, type := ← go.type env ((inner field).getLastD field) }
    return (.struct, fields.toArray)
  | _, some own =>
    let fields ← (← checkedOnes env .field (partsNamed .TupleField own) around).mapIdxM fun i field => do
      let vis ← (visOf env.module env.scope (part? .Visibility field) : M Vis)
      return { name := { name := toString i, offset := env.at field }, vis, type := ← go.type env ((inner field).getLastD field) }
    return (.tuple, fields.toArray)
  | none, none =>
    let isTuple := isA .TupleStruct tree || (part? .EnumVariantTuple tree).isSome
    return (if isTuple then .tuple else if (part? .EnumVariantStruct tree).isSome || hasSign "{" tree then .struct else .unit, #[])

/-- The bound that the trait of an implementation is. -/
def traitOfImpl (env : Env) (tree : Node) : L Bound := traitOf go nested env false false none tree

/-- What an item says without its body. -/
def declared (id : ItemId) : L Declared := do
  let world ← getThe World
  let item := world.items[id]!
  let (env, count) ← envOf 8 id
  let env := { env with isSignature := true }
  let own := genericParams item.tree
  let before := count - own.length
  let tree := item.tree
  match item.kind with
  | .function =>
    let abi := if item.isForeign then (item.block.findSome? fun own => if own.is "abi" then match own.input with
      | .list words => (words.head?).bind stringOf?
      | _ => none else none).or (some "C") else none
    let (generics, signature) ← signatureIn go env tree before abi
    return .function generics signature
  | .struct | .union =>
    let (shape, fields) ← fieldsOfData go env tree item.attributes
    return .data (← genericsIn go env tree before) #[{ item := id, shape, fields }]
  | .enum _ =>
    let variants ← item.children.mapM fun child => do
      let one := (← getThe World).items[child]!
      let (shape, fields) ← fieldsOfData go env one.tree item.attributes
      /- "Enum variants … are also public by default" (vis.default). -/
      let fields := fields.map fun field => { field with vis := item.vis }
      let discriminant ← (part? .EnumVariantDiscriminant one.tree).mapM fun own => anonymous { env with owner := some child } (innerOf own)
      return { item := child, shape, fields, discriminant }
    return .data (← genericsIn go env tree before) variants
  | .const => return .const (← genericsIn go env tree before) (← go.type env ((inner tree).headD tree))
  | .static => return .static (← go.type env (((inner tree).filter fun part => !isA .ItemSafety part).headD tree)) (hasSign "mut" tree)
  | .typeAlias =>
    let parts := (inner tree).filter fun part => !isA .GenericParams part && !isA .Bounds part && !isA .WhereClause part
    let bounds ← boundsOf go nested env (part? .Bounds tree)
    checkBounds env (env.at tree) .parameter bounds
    return .alias (← genericsIn go env tree before) (← (parts.head?).mapM (go.type { env with impls := if (world.crateAt item.parent).isLibrary then .opaque else .forbidden })) bounds
  | .trait _ =>
    let bounds ← boundsOf go nested env (part? .Bounds tree)
    checkBounds env (env.at tree) .supertraits bounds
    return .trait (← genericsIn go env tree before) bounds (hasSign "unsafe" tree) (hasSign "auto" tree)
  | .traitAlias => return .trait (← genericsIn go env tree before) (← boundsOf go nested env (part? .Bounds tree)) false false
  | .impl =>
    let parts := (inner tree).filter fun part => !isA .GenericParams part && !isA .WhereClause part && !isA .AssociatedItem part && !isA .InnerAttribute part
    let generics ← genericsIn go env tree before
    match isA .TraitImpl tree, parts with
    | true, [trait, type] => return .impl generics (hasSign "!" tree) (hasSign "unsafe" tree) (hasSign "const" tree) (some (← traitOfImpl go env trait)) (← go.type env type)
    | false, [type] => return .impl generics false (hasSign "unsafe" tree) (hasSign "const" tree) none (← go.type env type)
    | _, _ => wrong "items.impl.syntax" (env.at tree)
  | .anonymous => return .anonymous
  | _ => return .none

mutual
/-- How many `naked_asm!` the body of a naked function has, or nothing if there's anything else in it. Blocks around it are nothing (`docs/spec-issues/rust-naked-functions.md`). -/
def nakedIn : Expr → Option Nat
  | .mk _ (.asm true _) => some 1
  | .mk _ (.block _ (.mk _ statements result _ _ _)) => do
    let before ← nakedInAll statements
    match result with
    | some own => return before + (← nakedIn own)
    | none => return before
  | _ => none

def nakedInAll : List Stmt → Option Nat
  | [] => some 0
  | .expr own _ :: rest => do return (← nakedIn own) + (← nakedInAll rest)
  | .let .. :: _ => none
end

/-- "The function body must consist of exactly one `naked_asm!` macro invocation." (attributes.codegen.naked.body) A pattern would need more than that. -/
def checkNaked (tree : Node) (value : Expr) : L Unit := do
  let place := offsetOf tree
  let patterns := (((part? .FunctionParameters tree).map (partsNamed .FunctionParam)).getD []).filterMap fun param => (part? .FunctionParamPattern param).map innerOf
  let isPlain (pattern : Node) : Bool := (below? .WildcardPattern pattern).isSome || (below? .IdentifierPattern pattern).any fun own => !hasSign "ref" own && !hasSign "mut" own && (inner own).isEmpty
  let isMutSelf := (selfParam? tree).any fun own => match part? .ShorthandSelf own with
    | some short => hasSign "mut" short && !hasSign "&" short
    | none => (part? .TypedSelf own).any (hasSign "mut")
  if patterns.any (!isPlain ·) || isMutSelf || hasSign "async" ((part? .FunctionQualifiers tree).getD tree) || nakedIn value != some 1 then wrong "attributes.codegen.naked.body" place

/-- The body of an item, if it has one: of a function, of a constant or a static, or the expression that a type needs. -/
def bodyOf (id : ItemId) : L (Option Body) := do
  let item := (← getThe World).items[id]!
  let (env, _) ← envOf 8 id
  let env := { env with impls := .forbidden }
  let tree := item.tree
  let value (own : Node) : L (Option Body) := do
    let value ← go.expr env own
    let build ← getThe Build
    return some { value, variables := build.variables, labels := build.labels }
  match item.kind with
  | .function =>
    let some block := (inner tree).find? (fun part => match part with
      | .leaf (.fragment n _) => n == .BlockExpression
      | own => isA .BlockExpression own) | return none
    let qualifiers := (part? .FunctionQualifiers tree).getD tree
    let params := functionParams tree
    let (self', bound) ← match selfParam? tree with
      | some own =>
        let place := env.at own
        let word := own.leaves.find? (·.hasText "self")
        let name : Ident := { name := "self", mark := (word.map Word.mark).getD 0, offset := place }
        let isMut := match part? .ShorthandSelf own with
          | some short => hasSign "mut" short && !hasSign "&" short
          | none => (part? .TypedSelf own).any (hasSign "mut")
        let id ← newVariable name isMut
        pure ([Pat.ofVariable id isMut place], [(name, id)])
      | none => pure ([], [])
    let (patterns, others) ← patternsIn go env (params.map fun param => match part? .FunctionParamPattern param with
      | some own => innerOf own
      | none => .node .WildcardPattern [])
    let isNaked := hasAttribute "naked" item.attributes
    let env := { env with isFunction := true, isAsync := hasSign "async" qualifiers, isNaked, ribs := [.variables (bound ++ others)] }
    let value ← blockIn go env none false block
    if isNaked then checkNaked tree value
    let build ← getThe Build
    return some { params := self' ++ patterns, value, variables := build.variables, labels := build.labels }
  | .const | .static =>
    if !hasSign "=" tree then return none
    value ((inner tree).getLastD tree)
  | .anonymous => value tree
  | _ => return none
end

/-- Read an item's signature, and its body. -/
def readDeclared (id : ItemId) : M Declared := return (← (declared read' id).run {}).1
def readBody (id : ItemId) : M (Option Body) := return (← (bodyOf read' id).run {}).1

end Rust.Written
