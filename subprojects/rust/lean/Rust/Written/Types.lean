import Rust.Written.Macros

/-!
# Types and paths as they are written (type, paths, bound)

"Types in Rust … `Type`" are read into `Ty`, with each path resolved as far as names go. A macro in the place of a type is expanded.
-/

namespace Rust.Written

open Grammar Grammar.Reference Lexer Syntax Names

/-- The parts that are trees themselves, or what a macro has matched as a whole. -/
def inner (tree : Node) : List Node := (partsOf tree).filter fun part => match part with
  | .leaf (.fragment ..) => true
  | .leaf _ => false
  | _ => true

/-- Those of them that are no attributes. -/
def plainInner (tree : Node) : List Node := (inner tree).filter fun part => !isA .OuterAttribute part

/-- The first one of them. -/
def innerOf (tree : Node) : Node := (plainInner tree).headD tree

/-- What is left of an expression without what only wraps it: its own production, or that of what a macro has matched. -/
def unwrappedExpr (tree : Node) : Node :=
  match tree with
  | .leaf (.fragment _ inside) => unwrappedExpr inside
  | .node .Expression [one] | .node .ExpressionWithoutBlockNoAttrs [one] | .node .ExpressionWithBlockNoAttrs [one] | .node .OperatorExpression [one] | .node .RangeExpression [one]
  | .node .GroupedExpression [_, one, _] | .node .GroupedExpression [one] | .node .Scrutinee [one] | .node .MatchGuardScrutinee [one] => unwrappedExpr one
  | .node .ExpressionWithoutBlock parts => if h : parts ≠ [] then unwrappedExpr (parts.getLast h) else tree
  | .node .ExpressionWithBlock parts => if h : parts ≠ [] then unwrappedExpr (parts.getLast h) else tree
  | own => own
termination_by sizeOf tree
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals
    have := List.sizeOf_lt_of_mem (List.getLast_mem h)
    omega

/-- The segments of a path, each with its generic arguments. -/
def segmentsIn : (most : Nat) → Node → List (Ident × Option Node)
  | 0, _ => []
  | most + 1, tree => match tree with
    | .leaf (.fragment _ inside) => segmentsIn most inside
    | .leaf word => (word.ident?.map fun name => (name, none)).toList
    | .node n parts =>
      if n == .PathExprSegment || n == .TypePathSegment then
        let name := (parts.findSome? fun part => (part.leaves.head?).bind Word.ident?).getD { name := "_" }
        [(name, parts.find? (isA .GenericArgs))]
      else parts.flatMap (segmentsIn most)

/-- A path through a `Type`, if the type is one and nothing else: `T` or `a::B<C>`. -/
def typePath? (tree : Node) : Option Node := below? .TypePath (match tree with
  | .leaf (.fragment _ inside) => inside
  | own => own)

/-- The names of an `Abi`: "ABI strings" (items.extern.abi). -/
def abiOf (tree : Node) : String := ((tree.leaves.head?).bind stringOf?).getD "C"

/-- The ABI that `extern` names: "when the `extern` keyword is used and the `"ABI"` is omitted, the ABI used defaults to `"C"`" (items.fn.extern.default-extern). Without it, it's `"Rust"`. -/
def abiIn (qualifiers : Node) : String :=
  match part? .Abi qualifiers with
  | some abi => abiOf abi
  | none => if hasSign "extern" qualifiers then "C" else "Rust"

/-- The lifetimes that a `for<…>` binds. "`'_` and `'static` are not valid" here either. -/
def bindersOf (env : Env) (tree : Option Node) : L (List String) := do
  let some tree := tree | return []
  let some params := part? .GenericParams tree | return []
  let all ← those env (partsNamed .GenericParam params)
  for (rule, place) in wrongInParams (.node .GenericParams all) do wrong rule place
  all.mapM fun param => do
    match part? .LifetimeParam param with
    | some own =>
      let name := ((own.leaves.head?).bind Word.ident?).elim "" (·.name)
      /- "It is an error to shadow a generic parameter" (names.scopes.generic-parameters.shadow), a lifetime with a `for` too. -/
      if (env.lifetimes.any (·.1 == name) || env.binders.any (·.contains name)) && !(← crateAt env).isLibrary then wrong "names.scopes.generic-parameters.shadow" (env.at param)
      return name
    /- "Only lifetimes" are bound by these (bound.higher-ranked.intro). -/
    | none => wrong "bound.higher-ranked.intro" (offsetOf param)

/-- Make an item of an expression whose value a type needs. -/
def anonymous (env : Env) (tree : Node) : L Const := do
  let id ← (newItem { kind := .anonymous, name := { name := "_", offset := env.at tree }, parent := env.module, owner := env.owner, tree, vis := .within env.base, scope := env.scope } : M ItemId)
  return .body id

section
variable (go : Read)

mutual
/-- The generic arguments of a segment (paths.expr, paths.type). -/
def argsOf (most : Nat) (env : Env) (tree : Node) : L Args := do
  match most with
  | 0 => wrong "attributes.limits.recursion_limit.intro" (env.at tree)
  | most + 1 =>
  /- "Nested `impl Trait` is not allowed" but for an associated type. -/
  let positional := if env.isInImpl then { env with impls := .forbidden } else env
  if hasSign "(" tree then
    /- `Fn(A, B) -> C`: what it's called with is one tuple, and what comes out is the associated type `Output`. -/
    let params ← ((part? .TypeList tree).map inner).getD [] |>.mapM (go.type positional)
    let result ← match (inner tree).getLast? with
      | some last => if isA .TypeList last then pure (Ty.tuple []) else go.type env last
      | none => pure (.tuple [])
    return .mk [.type (.tuple params)] [.isType { name := "Output" } none result] true
  let all := ((part? .GenericArgList tree).map (partsNamed .GenericArg)).getD []
  let mut these := #[]
  let mut associated := #[]
  let mut last := 0
  for arg in all do
    let own := innerOf arg
    let (rank, reading) : Nat × L (Arg ⊕ Associated) := match own with
      | .node .Lifetime _ => (0, return .inl (.life (← lifeOf env own)))
      | .node .GenericArgsConst _ => (1, return .inl (.const (← constOf most env own)))
      | .node .GenericArgsBinding parts => (2, do
        let (name, args) := ((segmentsIn 8 own).head?).getD ({ name := "_" }, none)
        let args ← args.mapM (argsOf most env)
        return .inr (.isType name args (← go.type env (parts.getLastD own))))
      | .node .GenericArgsBounds parts => (2, do
        let (name, args) := ((segmentsIn 8 (parts.headD own)).head?).getD ({ name := "_" }, none)
        let args ← args.mapM (argsOf most env)
        return .inr (.isBounded name args (← boundsOf most env (part? .Bounds own))))
      | _ => (1, return .inl (← typeOrConst most positional own))
    /- "The order of generic arguments is restricted to lifetime arguments, then type arguments, then const arguments, then equality constraints." (paths.expr.argument-order) Types and constants may
    be mixed today. -/
    if rank < last then wrong "paths.expr.argument-order" (env.at own)
    last := rank
    match ← reading with
    | .inl one => these := these.push one
    | .inr one => associated := associated.push one
  return .mk these.toList associated.toList false

/-- "When there is ambiguity if a generic argument could be resolved as either a type or const argument, it is always resolved as a type." (items.generics.const.type-ambiguity) -/
def typeOrConst (most : Nat) (env : Env) (tree : Node) : L Arg := do
  match most with
  | 0 => wrong "attributes.limits.recursion_limit.intro" (env.at tree)
  | most + 1 =>
  match typePath? tree with
  | some path =>
    match segmentsIn 400 path with
    | [(name, none)] =>
      if (← resolve? env .type (isGlobalPath path) [name]).isNone then
        if let some (ref, count) ← resolve? env .value (isGlobalPath path) [name] then
          return .const (.path (← finished most env ref count [(name, none)]))
      return .type (← go.type env tree)
    | _ => return .type (← go.type env tree)
  | none => return .type (← go.type env tree)

/-- The path with its arguments, of which `count` segments have led to what it refers to. -/
def finished (most : Nat) (env : Env) (ref : Ref) (count : Nat) (segments : List (Ident × Option Node)) : L Path := do
  match most with
  | 0 => wrong "attributes.limits.recursion_limit.intro" 0
  | most + 1 =>
  if let some rule := wrongArgs? (← getThe World) ref ((segments.take count).map (·.2.isSome)) then wrong rule ((segments.head?.map (·.1.offset)).getD 0)
  let all ← segments.mapM fun (name, args) => return Segment.mk name (← args.mapM (argsOf most env))
  return .resolved ref (all.take count) (all.drop count)

/-- The length of an array or a generic argument. "Const arguments must be surrounded by braces unless they are a literal, an inferred const, or a single segment path."
(paths.expr.complex-const-params) -/
def constOf (most : Nat) (env : Env) (tree : Node) : L Const := do
  match most with
  | 0 => wrong "attributes.limits.recursion_limit.intro" (env.at tree)
  | most + 1 =>
  let own := match tree with
    | .leaf (.fragment _ inside) => inside
    | .node .GenericArgsConst [one] => one
    | own => own
  let own := unwrappedExpr own
  let isInBraces := isA .BlockExpression own
  /- "… possibly inside a block (such as `N` or `{N}`)" (items.generics.const.standalone) -/
  let own := match (part? .Statements own).map partsOf, isA .BlockExpression own with
    | some [.node .ExpressionWithoutBlock parts], true => .node .ExpressionWithoutBlock parts
    | _, _ => own
  let isNegative := (own.leaves.head?).any (·.hasText "-") && own.leaves.length == 2
  let literal := (below? .LiteralExpression own).or (if isA .GenericArgsConst own || isNegative then part? .LiteralExpression own else none)
  if (below? .UnderscoreExpression own).isSome then
    /- "An inferred const may not be surrounded by braces." (paths.expr.complex-const-params) -/
    if isInBraces then wrong "paths.expr.complex-const-params" (env.at tree)
    /- "The inferred const cannot be used in item signatures." (items.generics.const.inferred-constraint) -/
    if env.isSignature then wrong "items.generics.const.inferred-constraint" (env.at tree)
    return .inferred
  match literal, own.leaves with
  | some _, _ =>
    if let some (.token token _ _) := own.leaves.getLast? then
      if let some (type, value) ← (ofChecked (literalOf token (← crateAt env).isLibrary) : M _) then return .literal value type isNegative
    anonymous env own
  | none, _ =>
    let path := ((below? .PathInExpression own).or (below? .SimplePathSegment own)).or (if isA .GenericArgsConst own || (wordOf? own).any (·.ident?.isSome) then some ((part? .SimplePathSegment own).getD own) else none)
    match path with
    | some path =>
      let segments := segmentsIn 400 path
      match ← resolve? env .value (isGlobalPath path) (segments.map (·.1)) with
      | some (ref, count) => return .path (← finished most env ref count segments)
      | none => wrong (← missingRule env .value (segments.head?.map (·.1))) (env.at path)
    | none => anonymous env own

/-- The bounds of a `Bounds` node. -/
def boundsOf (most : Nat) (env : Env) (tree : Option Node) : L (List Bound) := do
  match most with
  | 0 => wrong "attributes.limits.recursion_limit.intro" 0
  | most + 1 => (((tree.map inner).getD []).mapM (boundOf most env))

/-- A bound: "a lifetime, a trait, or a use bound" (bound). -/
def boundOf (most : Nat) (env : Env) (tree : Node) : L Bound := do
  match most with
  | 0 => wrong "attributes.limits.recursion_limit.intro" (env.at tree)
  | most + 1 =>
  match tree with
  | .leaf (.fragment _ inside) => boundOf most env inside
  | .node .Bound [one] => boundOf most env one
  | .node .Lifetime _ => return .life (← lifeOf env tree)
  | .node .UseBound _ =>
    let args := ((part? .UseBoundGenericArgs tree).map (partsNamed .UseBoundGenericArg)).getD []
    return .use (← args.mapM fun arg => do
      match arg with
      | .node _ [.node .Lifetime _] => return .life (← lifeOf env (innerOf arg))
      | _ =>
        let name := (arg.leaves.head?).bind Word.ident?
        let some name := name | wrong "bound.use" (env.at arg)
        match ← resolve? env .type false [name], ← resolve? env .value false [name] with
        | some (ref, _), _ => return .type (.path (.resolved ref [.mk name none] []))
        | _, some (ref, _) => return .const (.path (.resolved ref [.mk name none] []))
        | _, _ => wrong "names.scopes.intro" (env.at arg))
  | .node .TraitBound _ => traitOf most env (hasSign "?" tree) ((part? .BoundConstness tree).isSome) (part? .ForLifetimes tree) (((partsOf tree).find? fun part => isA .TypePath part).getD tree)
  | _ => traitOf most env false false none tree

/-- The bound that a path to a trait is. -/
def traitOf (most : Nat) (env : Env) (isRelaxed isConst : Bool) (binder : Option Node) (path : Node) : L Bound := do
  match most with
  | 0 => wrong "attributes.limits.recursion_limit.intro" (env.at path)
  | most + 1 =>
  let names ← bindersOf env binder
  let env := { env with binders := names :: env.binders }
  let segments := segmentsIn 400 path
  match ← resolve? env .type (isGlobalPath path) (segments.map (·.1)) with
  | some (.item id, count) =>
    let isTrait := match ((← getThe World).items[id]!).kind with
      | .trait _ | .traitAlias => true
      | _ => false
    /- "Trait bounds … `TypePath`": a path to a trait. -/
    if !isTrait || count != segments.length then wrong "bound.intro" (env.at path)
    if let some rule := wrongArgs? (← getThe World) (.item id) (segments.map (·.2.isSome)) then wrong rule (env.at path)
    let all ← segments.mapM fun (name, args) => return Segment.mk name (← args.mapM (argsOf most env))
    return .trait names isRelaxed isConst id all
  | some _ => wrong "bound.intro" (env.at path)
  | none => wrong "names.scopes.intro" (env.at path)
end

/-- How deep arguments and bounds may go without a type in between. -/
def nested : Nat := 1000

/-- A path in the place of a type. "Before the 2021 edition, the `dyn` keyword may be omitted" in front of a trait (type.trait-object.syntax-edition2021). -/
def pathType (env : Env) (tree : Node) : L Ty := do
  let segments := segmentsIn 400 tree
  match ← resolve? env .type (isGlobalPath tree) (segments.map (·.1)) with
  | some (ref, count) =>
    let world ← getThe World
    match ref with
    | .module _ => wrong "names.scopes.intro" (env.at tree)
    | .item id =>
      match (world.items[id]!).kind with
      | .trait _ | .traitAlias =>
        if count == segments.length then
          if (world.editionOf (markOf tree) env.module).isFrom .e2021 then wrong "type.trait-object.syntax-edition2021" (env.at tree)
          return .object [← traitOf go nested env false false none tree]
        else return .path (← finished go nested env ref count segments)
      /- "Each variant defines its type in the type namespace, though that type cannot be used as a type specifier." (items.enum.constructor-namespace) -/
      | .variant => wrong "items.enum.constructor-namespace" (env.at tree)
      | _ => return .path (← finished go nested env ref count segments)
    | _ => return .path (← finished go nested env ref count segments)
  | none => wrong (← missingRule env .type (segments.head?.map (·.1))) (env.at tree)

/-- `<T>::name` and `<T as Trait>::name` (paths.qualified), with what stands behind. -/
def qualified (env : Env) (tree : Node) : L Path := do
  let head := (part? .QualifiedPathType tree).getD tree
  let type ← go.type env (innerOf head)
  let rest ← (((partsOf tree).filter fun part => !isA .QualifiedPathType part).flatMap (segmentsIn 400)).mapM fun (name, args) => return Segment.mk name (← args.mapM (argsOf go nested env))
  if hasSign "as" head then
    match ← traitOf go nested { env with binders := env.binders } false false none ((inner head).getLastD head) with
    | .trait _ _ _ trait own => return .ofTrait type trait own rest
    | _ => wrong "bound.intro" (env.at head)
  else return .ofType type rest

/-- "A function pointer type" (type.fn-pointer). -/
def functionType (env : Env) (tree : Node) : L Ty := do
  let names ← bindersOf env (part? .ForLifetimes tree)
  let env := { env with binders := names :: env.binders, impls := .forbidden }
  let qualifiers := (part? .FunctionTypeQualifiers tree).getD tree
  let params := ((part? .FunctionParametersMaybeNamedVariadic tree).map innerOf).getD (.node .MaybeNamedFunctionParameters [])
  let all ← those env ((partsOf params).filter (isA .MaybeNamedParam))
  let params' ← all.mapM fun param => go.type env ((inner param).getLastD param)
  let result ← match part? .BareFunctionReturnType tree with
    | some own => go.type env (innerOf own)
    | none => pure (.tuple [])
  let abi := abiIn qualifiers
  let isVariadic ← if isA .MaybeNamedFunctionParametersVariadic params then (·.isSome) <$> attributesAt env params else pure false
  if let some rule := wrongAbi? abi then wrong rule (env.at tree)
  if isVariadic && !variadicAbis.contains abi then wrong "items.extern.variadic.conventions" (env.at tree)
  let isUnit := (part? .BareFunctionReturnType tree).all fun own => (below? .TupleType (innerOf own)).any fun type => (inner type).isEmpty
  /- "An `extern "custom"` function pointer must follow the rules in items.fn.extern.custom.signature": unsafe, without parameters, and nothing but the unit type behind `->`. -/
  if abi == "custom" && (!hasSign "unsafe" qualifiers || !all.isEmpty || !isUnit) then wrong "type.fn-pointer.extern-custom" (env.at tree)
  return .function names (hasSign "unsafe" qualifiers) abi params' isVariadic result

/-- `impl Trait`: "in argument position, … an anonymous type parameter", and behind `->` "an abstract return type" (type.impl-trait). -/
def implType (env : Env) (tree : Node) : L Ty := do
  let bounds ← match part? .Bounds tree with
    | some own => boundsOf go nested { env with isInImpl := true } (some own)
    | none => ((part? .TraitBound tree).toList).mapM (boundOf go nested { env with isInImpl := true })
  let build ← getThe Build
  let lives := livesIn env tree
  let isResult := env.impls == .opaque
  checkBounds env (env.at tree) (if isResult then .result else .argument) bounds
  let uses := bounds.filterMap fun own => match own with
    | .use these => some these
    | _ => none
  if isResult && !(← crateAt env).isLibrary then
    let others := ((part? .Bounds tree).map (partsNamed .Bound)).getD [] |>.filter fun own => (below? .UseBound own).isNone
    for these in uses do if let some rule := wrongUse? env (!build.anonymous.isEmpty) (others.flatMap (livesIn env)) these then wrong rule (env.at tree)
  /- "Impl trait types can only reference lifetimes declared on a function or implementation." (names.scopes.lifetimes.impl-trait) From the 2024 edition on one behind `->` has all that are in scope,
  unless `use<…>` says which. -/
  let hasAll := isResult && uses.isEmpty && ((← getThe World).editionOf (markOf tree) env.module).isFrom .e2024
  if env.binders.any (!·.isEmpty) && (hasAll || lives.any (· matches .bound ..)) then wrong "names.scopes.lifetimes.impl-trait" (env.at tree)
  match env.impls with
  | .param =>
    let index := build.first + build.anonymous.size
    let name : Ident := { name := s!"impl {index}", offset := env.at tree }
    modify fun build => { build with anonymous := build.anonymous.push { name, is := .type, bounds, isAnonymous := true } }
    return .path (.resolved (.typeParam index name.name) [.mk name none] [])
  | .opaque =>
    let index := (← getThe Build).opaques.size
    modify fun build => { build with opaques := build.opaques.push bounds }
    return .opaque index bounds
  | .forbidden => wrong "type.impl-trait.intro" (env.at tree)

/-- The path that a trait object type of an edition before 2021 is, if it has no `dyn` and no other bound. -/
def onlyPath? (tree : Node) : Option Node :=
  let bounds := match part? .Bounds tree with
    | some own => (inner own).map innerOf
    | none => (part? .TraitBound tree).toList
  match hasSign "dyn" tree, bounds with
  | false, [bound] => if isA .TraitBound bound && !hasSign "?" bound && (part? .ForLifetimes bound).isNone && (part? .BoundConstness bound).isNone then part? .TypePath bound else none
  | _, _ => none

/-- A type that a tree says. -/
def typeIn (env : Env) (tree : Node) : L Ty := do
  match tree with
  | .leaf (.fragment _ inside) => go.type env inside
  | .node .NeverType _ => return .never
  | .node .InferredType _ => if env.isSignature then wrong "type.inferred.constraint" (env.at tree) else return .inferred
  | .node .TypePath _ => pathType go env tree
  | .node .QualifiedPathInType _ => return .path (← qualified go env tree)
  | .node .TupleType _ => return .tuple (← (inner tree).mapM (go.type env))
  | .node .RawPointerType _ => return .pointer (hasSign "mut" tree) (← go.type env (innerOf tree))
  | .node .ReferenceType _ =>
    let life ← match part? .Lifetime tree with
      | some own => lifeOf env own
      | none => pure .elided
    return .reference life (hasSign "mut" tree) (← go.type env ((inner tree).getLastD tree))
  | .node .ArrayType _ =>
    match inner tree with
    | [of, length] => return .array (← go.type env of) (← constOf go nested { env with lifetimes := [] } length)
    | _ => wrong "type.array.syntax" (env.at tree)
  | .node .SliceType _ => return .slice (← go.type env (innerOf tree))
  | .node .BareFunctionType _ => functionType go env tree
  | .node .ImplTraitType _ | .node .ImplTraitTypeOneBound _ => implType go env tree
  | .node .TraitObjectType _ | .node .TraitObjectTypeOneBound _ =>
    /- Without `dyn` a single path is read as a bound, and can be a type. -/
    if let some path := onlyPath? tree then return ← pathType go env path
    let bounds ← match part? .Bounds tree with
      | some own => boundsOf go nested env (some own)
      | none => ((part? .TraitBound tree).toList).mapM (boundOf go nested env)
    checkBounds env (env.at tree) .object bounds
    return .object bounds
  | .node .MacroInvocation _ =>
    let (path, words) := invocationOf tree
    match ← expand env path words (env.at tree) .ty with
    | .words all grammar env => go.type env (← readAs env grammar .«Type» all)
    /- `pattern_type!(u32 is 1..)` of the library, whose values are those of the type that the pattern matches. -/
    | .builtin "pattern_type" id env =>
      let grammar ← (grammarOf (← getThe World).crates[((← getThe World).macros[id]!).crate]!.edition true : M Ready.Grammar)
      let type := words.takeWhile fun word => !word.hasText "is"
      let pattern := words.drop (type.length + 1)
      let type ← go.type env (← readAs env grammar .«Type» type)
      if (pattern.head?).any (·.hasText "!") then return .restricted type (.mk (env.at tree) .notNull)
      return .restricted type (← go.pattern env (← readAs env grammar .Pattern pattern))
    | .builtin name _ _ => missing s!"macro.invocation.intro: {name}!" (env.at tree)
  | .node _ [one] => go.type env one
  | .node .ParenthesizedType _ => go.type env (innerOf tree)
  | _ => wrong "type.name.syntax" (env.at tree)
end


end Rust.Written
