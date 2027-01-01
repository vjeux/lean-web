import Rust.Written.Format

/-!
# Expressions as they are written (expr)

"An expression may have two roles: it always produces a value, and it may have effects" (expr.intro). Here each gets its parts, its variables, its labels and its items by name. What the Reference
explains by other Rust becomes that: `for`, `while`, `?`, ranges and destructuring assignments.
-/

namespace Rust.Written

open Grammar Grammar.Reference Lexer Syntax Names

/-- A path into the library as an expression. -/
def library (names : List String) (place : Nat) : L Expr := return .mk place (.path (← libraryPath .value names place))

/-- A call of a function of the library. -/
def callOf (names : List String) (arguments : List Expr) (place : Nat) : L Expr := return .mk place (.call (← library names place) arguments)

/-- A variable that nobody can name: "the variable names … are for exposition only, they do not actually have names the user can type" (expr.loop.for.lang-items). -/
def unnamed (name : String) (isMut : Bool := false) : L LocalId := newVariable { name := "‹" ++ name ++ "›" } isMut

def Pat.ofVariable (id : LocalId) (isMut : Bool) (place : Nat) : Pat := .mk place (.variable id none isMut none)

def Stmt.ofLet (pattern : Pat) (initializer : Option Expr) : Stmt := .let pattern none initializer none false

/-- The operators by their signs (expr.arith-logic, expr.cmp). -/
def operatorOf : List (String × BinaryOp) :=
  [("+", .add), ("-", .sub), ("*", .mul), ("/", .div), ("%", .rem), ("&", .and), ("|", .or), ("^", .xor), ("<<", .shl), (">>", .shr), ("==", .eq), ("!=", .ne), ("<", .lt), ("<=", .le), (">", .gt),
   (">=", .ge)]

/-- The signs that stand directly in a node. -/
def signsIn (tree : Node) : List String := (partsOf tree).filterMap fun part => (wordOf? part).bind fun word => match word with
  | .token own _ _ => some own.text
  | .fragment .. => none

section
variable (go : Read)

/-- A path as an expression "denotes either a local variable or an item" (expr.path.intro). -/
def pathIn (env : Env) (tree : Node) : L Expr := do
  let place := env.at tree
  let own := (below? .PathInExpression tree).getD tree
  match segmentsIn 400 own, isGlobalPath own, (below? .QualifiedPathInExpression tree).isSome with
  | [(name, none)], false, false =>
    match variable? (← getThe World) env.ribs false name with
    | .variable id => return .mk place (.local id)
    | .forbidden rule => wrong rule place
    | .no => return .mk place (.path (← valuePath go env .value tree))
  | _, _, _ => return .mk place (.path (← valuePath go env .value tree))


/-- The parts of a list that are compiled: elements may have attributes (expr.attr.restriction). -/
def listIn (env : Env) (tree : Option Node) : L (List Expr) := do
  let all ← ((tree.map inner).getD []).mapM (go.expr { env with spot := .element })
  return all.filter fun one => !(one.is matches .absent)

/-- The fields of a struct expression: "it is allowed to write `fieldname` as a shorthand for `fieldname: fieldname`" (expr.struct.field.named). -/
def fieldsIn (env : Env) (tree : Node) : L (List (Ident × Node × Bool)) := do
  let fields ← checkedOnes env .exprField (((part? .StructExprFields tree).map (partsNamed .StructExprField)).getD [])
  fields.mapM fun field => do
    let plain := (partsOf field).filter fun part => !isA .OuterAttribute part
    let word := (plain.head?).bind wordOf?
    let name := ((word.bind Word.ident?).getD { name := (word.map Word.text).getD "", offset := env.at field })
    if hasSign ":" field then return (name, plain.getLastD field, false) else return (name, field, true)

/-- The value of a shorthand field: the variable or the constant of that name. -/
def shorthand (env : Env) (name : Ident) (place : Nat) : L Expr := do
  match variable? (← getThe World) env.ribs false name with
  | .variable id => return .mk place (.local id)
  | .forbidden rule => wrong rule place
  | .no => match ← resolve? env .value false [name] with
    | some (ref, 1) => return .mk place (.path (.resolved ref [.mk name none] []))
    | _ => wrong (← missingRule env .value (some name)) place

/-- The name that stands for a struct, a variant or a union in an expression. -/
def structPathIn (env : Env) (tree : Node) : L Path := valuePath go env .type ((partsOf tree).headD tree)

/-- "These expressions are paths which refer to local variables, static variables, dereferences (`*expr`), array indexing expressions (`expr[expr]`), field references (`expr.f`) and parenthesized place
expressions." (expr.place-value.place-expr-kinds) -/
def isPlace (world : World) (own : Expr) : Bool :=
  match own.is with
  | .local _ | .dereference _ | .index .. | .field .. => true
  | .path (.resolved (.item id) _ []) => (world.items[id]!).kind == .static
  | _ => false

/-- Whether an expression can only be the left side of a destructuring assignment: "tuples of assignee expressions, slices of assignee expressions, tuple structs of assignee expressions, structs of
assignee expressions, unit structs", and underscores (expr.place-value.assignee). -/
def isDestructuring (tree : Node) : Bool :=
  match unwrappedExpr tree with
  | .node .TupleExpression _ | .node .ArrayExpression _ | .node .StructExpression _ | .node .CallExpression _ | .node .UnderscoreExpression _ => true
  | _ => false

/-- "Instead, a group of expressions that correspond to patterns are designated to be assignee expressions … Assignee expressions are then desugared to pattern matches followed by sequential
assignment." (expr.assign.destructure.assignee) Gives the pattern, and each variable of it with the place that it goes to. -/
def assigneeIn : (most : Nat) → Env → Node → L (Pat × List (LocalId × Expr))
  | 0, env, tree => wrong "attributes.limits.recursion_limit.intro" (env.at tree)
  | most + 1, env, tree => do
    let place := env.at tree
    let own := unwrappedExpr tree
    /- "Underscore expressions and empty range expressions may be used to ignore certain values, without binding them." (expr.assign.destructure.discard-value) -/
    let all (isSlice : Bool) (trees : List Node) : L (List Pat × List (LocalId × Expr)) := do
      let parts ← (← trees.filterM (isCompiled env .element true)).mapM fun part =>
        if isA .RangeFullExpr (unwrappedExpr part) then return (Pat.mk (env.at part) .rest, []) else assigneeIn most env part
      if 1 < (parts.filter fun (pattern, _) => pattern.is matches .rest).length then wrong "patterns.rest.allowed-patterns" place
      discard (pure isSlice)
      return (parts.map (·.1), (parts.map (·.2)).flatten)
    match own with
    | .node .UnderscoreExpression _ => return (.mk place .wildcard, [])
    | .node .TupleExpression _ =>
      let (items, places) ← all false (((part? .TupleElements own).map inner).getD [])
      return (.mk place (.tuple items), places)
    | .node .ArrayExpression _ =>
      let elements := part? .ArrayElements own
      if elements.any (hasSign ";") then wrong "expr.place-value.assignee" place
      let (items, places) ← all true ((elements.map inner).getD [])
      return (.mk place (.slice items), places)
    | .node .CallExpression _ =>
      let path := (below? .PathExpression (unwrappedExpr ((partsOf own).headD own)))
      let some path := path | wrong "expr.place-value.assignee" place
      let (items, places) ← all false (((part? .CallParams own).map inner).getD [])
      let path ← valuePath go env .value path
      if let .resolved (.item id) _ [] := path then
        if ((← getThe World).items[id]!).kind == .function then wrong "expr.place-value.assignee" place
      return (.mk place (.tupleStruct path items), places)
    | .node .StructExpression _ =>
      let path ← structPathIn go env own
      let parts ← (← fieldsIn env own).mapM fun (name, tree, isShort) => do
        if isShort then
          let id ← unnamed name.name
          return (PatField.mk name (.ofVariable id false (env.at tree)), [(id, ← shorthand env name (env.at tree))])
        else
          let (pattern, places) ← assigneeIn most env tree
          return (PatField.mk name pattern, places)
      let base := (part? .StructBase own).or ((part? .StructExprFields own).bind (part? .StructBase))
      if base.any fun base => !(inner base).isEmpty then wrong "expr.place-value.assignee" place
      return (.mk place (.struct path (parts.map (·.1)) base.isSome), (parts.map (·.2)).flatten)
    | _ =>
      /- A unit struct, or a place. -/
      let value ← go.expr env own
      if let .path (.resolved (.ctor _) ..) := value.is then
        if let .mk _ (.path path) := value then return (.mk place (.path path), [])
      if !isPlace (← getThe World) value && !(value.is matches .path _ | .wrong) then wrong "expr.place-value.assignee" place
      let id ← unnamed "lhs"
      return (.ofVariable id false place, [(id, value)])

/-- An assignment. "The assigned value operand is evaluated first, followed by the assignee expression." (expr.assign.evaluation-order) -/
def assignIn (env : Env) (left right : Node) (place : Nat) : L Expr := do
  let value ← go.expr env right
  if !isDestructuring left then
    let target ← go.expr env left
    /- "An assignment expression consists of a mutable assignee expression", which a value is not (expr.assign.assignee). -/
    if !isPlace (← getThe World) target && !(target.is matches .path _ | .wrong) then wrong "expr.assign.assignee" place
    return .mk place (.assign target value)
  /- `{ let (_a, _b) = (3, 4); a = _a; b = _b; }` (expr.assign.destructure.irrefutable) -/
  let (pattern, places) ← assigneeIn go 1000 env left
  let steps := places.map fun (id, target) => Stmt.expr (.mk place (.assign target (.mk place (.local id)))) true
  return .mk place (.block none (.mk false (.ofLet (.mk place (.exact pattern)) (some value) :: steps) none env.module true place))

/-- `a..b` and its kin "will construct an object of one of the `std::ops::Range` (or `core::ops::Range`) variants" (expr.range.behavior). `a..=b` is made by `RangeInclusive::new`. -/
def rangeOf (env : Env) (n : Name) (parts : List Node) (place : Nat) : L Expr := do
  let values ← parts.mapM (go.expr env)
  let own (name : String) (fields : List String) : L Expr := do
    let path ← libraryPath .type ["ops", name] place
    return .mk place (.struct path ((fields.zip values).map fun (name, value) => .mk { name } value) .none)
  match n with
  | .RangeExpr => own "Range" ["start", "end"]
  | .RangeFromExpr => own "RangeFrom" ["start"]
  | .RangeToExpr => own "RangeTo" ["end"]
  | .RangeFullExpr => library ["ops", "RangeFull"] place
  | .RangeInclusiveExpr => callOf ["ops", "RangeInclusive", "new"] values place
  | _ => own "RangeToInclusive" ["end"]

/-- The `try` block that a `?` leaves, if one is around it and no function in between. -/
def attempt? : List Rib → Option LabelId
  | [] | .function _ :: _ | .constant :: _ => none
  | .attempt id :: _ => some id
  | _ :: ribs => attempt? ribs

/-- "The try propagation expression is currently roughly equivalent to" a `match` on `Try::branch` (expr.try.intro). In a `try` block of the library it's that block which gets what
`residual_into_try_type` makes of the residual: "used in `try {}` blocks so the type produced in the `?` desugaring depends on the residual type" (core::ops::try_trait). -/
def tryOf (env : Env) (value : Expr) (place : Nat) : L Expr := do
  let attempt := attempt? env.ribs
  if attempt.isNone && !env.canReturn then wrong "expr.return.behavior" place
  let branch ← callOf ["ops", "Try", "branch"] [value] place
  let val ← unnamed "val"
  let residual ← unnamed "residual"
  let continue' ← libraryPath .value ["ops", "ControlFlow", "Continue"] place
  let break' ← libraryPath .value ["ops", "ControlFlow", "Break"] place
  let back ← match attempt with
    | some id => do pure (ExprIs.break id (some (← callOf ["ops", "try_trait", "residual_into_try_type"] [.mk place (.local residual)] place)))
    | none => do pure (ExprIs.return (some (← callOf ["ops", "FromResidual", "from_residual"] [.mk place (.local residual)] place)))
  return .mk place (.match branch
    [.mk (.mk place (.tupleStruct continue' [.ofVariable val false place])) none (.mk place (.local val)),
     .mk (.mk place (.tupleStruct break' [.ofVariable residual false place])) none (.mk place back)])

/-- A `BlockExpression` or one of its kin as an expression. -/
def blockIn (env : Env) (label : Option LabelId) (isUnsafe : Bool) (tree : Node) : L Expr := do
  match ← go.block env tree with
  | .mk _ statements result module isNew offset => return .mk offset (.block label (.mk isUnsafe statements result module isNew offset))

/-- "A try block creates a new scope one can use the `?` operator in" (the Unstable Book, try_blocks), and its value is wrapped by `Try::from_output`. -/
def attemptIn (env : Env) (tree : Node) : L Expr := do
  let place := env.at tree
  let id ← newLabel
  match ← go.block { env with ribs := .attempt id :: env.ribs } (innerOf tree) with
  | .mk isUnsafe statements result module isNew offset =>
    let value ← callOf ["ops", "Try", "from_output"] [result.getD (.mk place (.tuple []))] place
    return .mk place (.block (some id) (.mk isUnsafe statements (some value) module isNew offset))

/-- The conditions of an `if`, a `while` or a guard, and what is in scope behind them: "the bindings of each pattern are put into scope to be available for the next condition operand and the
consequent block" (expr.if.chains.bindings). -/
def conditionsIn (env : Env) (tree : Node) : L (Expr × Env) := do
  let place := env.at tree
  let own := match tree with
    | .node .Conditions [one] | .node .MatchConditions [one] => one
    | own => own
  match own with
  | .node .LetChain parts | .node .MatchGuardChain parts =>
    let parts := parts.filter fun part => (nameOf part).isSome
    /- "Before the 2024 edition, let chains are not supported. That is, the LetChain grammar is not allowed in an `if` expression." (expr.if.edition2024) -/
    if 1 < parts.length && isA .LetChain own && !((← getThe World).editionOf (markOf tree) env.module).isFrom .e2024 then wrong "expr.if.edition2024" place
    let mut env := env
    let mut all : Option Expr := none
    for part in parts do
      let (one, next) ← conditionIn env part
      env := next
      all := some (match all with
        | none => one
        | some before => .mk place (.lazy true before one))
    return (all.getD default, env)
  | own => return (← go.expr env own, env)
where
  /-- "Condition operands must be either an Expression with a boolean type or a conditional `let` match." (expr.if.condition) -/
  conditionIn (env : Env) (tree : Node) : L (Expr × Env) := do
    match inner tree |>.filter fun part => !isA .OuterAttribute part with
    | [pattern, scrutinee] =>
      /- The grammar has attributes here, which `rustc` takes nowhere but where expressions may have some (`docs/spec-issues/rust-attributes-of-expressions.md`). -/
      if !(attributesOf tree).isEmpty && !(← crateAt env).isLibrary then wrong "expr.attr.restriction" (env.at tree)
      let value ← go.expr env scrutinee
      let (pattern, bound) ← wholePattern go env pattern
      return (.mk (env.at tree) (.let pattern value), { env with ribs := .variables bound :: env.ribs })
    | [one] => return (← go.expr env one, env)
    | _ => wrong "expr.if.syntax" (env.at tree)

/-- `if` with its blocks, and another `if` behind `else` (expr.if). -/
def ifIn (env : Env) (tree : Node) : L Expr := do
  let place := env.at tree
  match inner tree with
  | condition :: consequent :: rest =>
    let (condition, inside) ← conditionsIn go env condition
    let consequent ← blockIn go inside none false consequent
    let alternative ← (rest.head?).mapM fun tree => if isA .IfExpression tree then go.expr env tree else blockIn go env none false tree
    return .mk place (.if condition consequent alternative (((← getThe World).editionOf (markOf tree) env.module).isFrom .e2024))
  | _ => wrong "expr.if.syntax" place

/-- "A `match` expression branches on a pattern." (expr.match.intro) "Variables bound within the pattern are scoped to the match guard and the arm's expression." (expr.match.pattern-vars) -/
def matchIn (env : Env) (tree : Node) : L Expr := do
  let place := env.at tree
  let some scrutinee := part? .Scrutinee tree | wrong "expr.match.syntax" place
  let scrutinee ← go.expr env (innerOf scrutinee)
  let parts := ((part? .MatchArms tree).map inner).getD []
  return .mk place (.match scrutinee (← armsIn env parts))
where
  armsIn (env : Env) : List Node → L (List Arm)
    | arm :: body :: rest => do
      let others ← armsIn env rest
      if (← checkedAt env .arm arm).isNone then return others
      let plain := (inner arm).filter fun part => !isA .OuterAttribute part
      let (pattern, bound) ← wholePattern go env (plain.headD arm)
      let env := { env with ribs := .variables bound :: env.ribs }
      match part? .MatchArmGuard arm with
      | some own =>
        let (condition, inside) ← conditionsIn go env (innerOf own)
        return .mk pattern (some condition) (← go.expr inside body) :: others
      | none => return .mk pattern none (← go.expr env body) :: others
    | _ => return []

/-- The label of a loop or a block. "`'_` is not a valid loop label." (expr.loop.label.ref) -/
def labelIn (env : Env) (tree : Node) (isLoop hasValue : Bool) : L (LabelId × Env) := do
  let id ← newLabel
  let name := ((part? .LoopLabel tree).bind fun own => own.leaves.head?).bind Word.ident?
  return (id, { env with ribs := .label name id isLoop hasValue :: env.ribs })

/-- `loop`, `while`, `for` and labeled blocks (expr.loop). -/
def loopIn (env : Env) (tree : Node) : L Expr := do
  let place := env.at tree
  let own := (inner tree).getLastD tree
  match own with
  | .node .InfiniteLoopExpression _ =>
    let (id, env) ← labelIn env tree true true
    return .mk place (.loop id (← go.block env (innerOf own)))
  | .node .PredicateLoopExpression _ =>
    /- "A `while let` loop is equivalent to a `loop` expression containing a `match` expression" that breaks where nothing matches (expr.loop.while.let.desugar). -/
    let (id, env) ← labelIn env tree true false
    match inner own with
    | [condition, body] =>
      let (condition, inside) ← conditionsIn go { env with ribs := .condition :: env.ribs } condition
      let inside := { inside with ribs := inside.ribs.filter fun rib => !(rib matches .condition) || env.ribs.any (· matches .condition) }
      let body ← blockIn go inside none false body
      let break' := Expr.mk place (.break id none)
      let step := Expr.mk place (.if condition body (some break') true)
      return .mk place (.loop id (.mk false [] (some step) env.module true place))
    | _ => wrong "expr.loop.while.syntax" place
  | .node .IteratorLoopExpression _ =>
    match inner own with
    | [pattern, iterator, body] =>
      /- "The scope does not extend into … the iterator expression of the defining `for` loop." (names.scopes.loop-label.scope) -/
      let iterator ← go.expr env iterator
      let (id, env) ← labelIn env tree true false
      let (pattern, bound) ← wholePattern go env pattern
      let body ← blockIn go { env with ribs := .variables bound :: env.ribs } none false body
      forOf env id pattern iterator body place
    | _ => wrong "expr.loop.for.syntax" place
  | .node .LabelBlockExpression _ =>
    let (id, env) ← labelIn env tree false true
    blockIn go env (some id) false (innerOf own)
  | _ => wrong "expr.loop.syntax" place
where
  /-- "A `for` loop is equivalent to a `loop` expression containing a `match` expression as follows" (expr.loop.for.desugar):
  `{ let result = match IntoIterator::into_iter(iter_expr) { mut iter => 'label: loop { let mut next; match Iterator::next(&mut iter) { Option::Some(val) => next = val, Option::None => break, }; let
  PATTERN = next; let () = { /* loop body */ }; }, }; result }` -/
  forOf (env : Env) (id : LabelId) (pattern : Pat) (iterator body : Expr) (place : Nat) : L Expr := do
    let iter ← unnamed "iter" true
    let next ← unnamed "next" true
    let val ← unnamed "val"
    let result ← unnamed "result"
    let local' (id : LocalId) : Expr := .mk place (.local id)
    let step ← callOf ["iter", "Iterator", "next"] [.mk place (.borrow true (local' iter))] place
    let some' ← libraryPath .value ["option", "Option", "Some"] place
    let none' ← libraryPath .value ["option", "Option", "None"] place
    let choose := Expr.mk place (.match step
      [.mk (.mk place (.tupleStruct some' [.ofVariable val false place])) none (.mk place (.assign (local' next) (local' val))),
       .mk (.mk place (.path none')) none (.mk place (.break id none))])
    let inside := Block.mk false
      [.ofLet (.ofVariable next true place) none, .expr choose true, .ofLet pattern (some (local' next)), .ofLet (.mk place (.tuple [])) (some body)] none env.module true place
    let begin ← callOf ["iter", "IntoIterator", "into_iter"] [iterator] place
    let all := Expr.mk place (.match begin [.mk (.ofVariable iter true place) none (.mk place (.loop id inside))])
    return .mk place (.block none (.mk false [.ofLet (.ofVariable result false place) (some all)] (some (local' result)) env.module true place))

/-- `break` and `continue` (expr.loop.break, expr.loop.continue), which a label can lead to an outer loop. -/
def jumpIn (env : Env) (isBreak : Bool) (tree : Node) : L Expr := do
  let place := env.at tree
  let name := (partsOf tree).findSome? fun part => (wordOf? part).bind fun word => if word.text.startsWith "'" then word.ident? else none
  let value := (inner tree).head?
  let (id, hasValue) ← match name with
    | some name => match label? (← getThe World) env.ribs name with
      | some (id, isLoop, hasValue) =>
        /- "All except labeled block expressions support `continue` expressions." (expr.loop.continue-label) -/
        if !isBreak && !isLoop then wrong "expr.loop.continue-label" place
        pure (id, hasValue)
      | none => wrong "names.scopes.loop-label.scope" place
    | none => match loop? env.ribs with
      | .ok own => pure own
      | .error rule => wrong (if isBreak || rule != "expr.loop.break.value" then rule else "expr.loop.continue.in-loop-only") place
  if !isBreak then return .mk place (.continue id)
  if value.isSome && !hasValue then wrong "expr.loop.explicit-result" place
  return .mk place (.break id (← value.mapM (go.expr env)))

/-- The parameters of a closure or a function, whose variables must all have names of their own, and what they bind. -/
def patternsIn (env : Env) (trees : List Node) : L (List Pat × List (Ident × LocalId)) := do
  let before ← getThe Build
  modify fun build => { build with bound := [], known := [] }
  let all ← trees.mapM (go.pattern env)
  let bound := (← getThe Build).bound
  modify fun build => { build with bound := before.bound, known := before.known }
  return (all, bound)

/-- "A closure expression … defines a closure type and evaluates to a value of that type." (expr.closure.intro) -/
def closureIn (env : Env) (tree : Node) : L Expr := do
  let place := env.at tree
  let isAsync := hasSign "async" tree
  let params ← checkedOnes env .param (((part? .ClosureParameters tree).map (partsNamed .ClosureParam)).getD [])
  let plain (param : Node) : List Node := (inner param).filter fun part => !isA .OuterAttribute part
  let (patterns, bound) ← patternsIn go env (params.map fun param => (plain param).headD param)
  let types ← params.mapM fun param => ((plain param)[1]?).mapM (go.type env)
  let behind := (inner tree).filter fun part => !isA .ClosureParameters part
  let (result, body) ← match behind with
    | [body] => pure (none, body)
    | [type, body] => pure (some (← go.type env type), body)
    | _ => wrong "expr.closure.syntax" place
  let inside := { env with ribs := .variables bound :: .function isAsync :: env.ribs }
  let head : ClosureHead := { isMove := hasSign "move" tree, isAsync, isConst := hasSign "const" tree }
  return .mk place (.closure head ((patterns.zip types).map fun (pattern, type) => .mk pattern type) result (← go.expr inside body))

/-- `&x`, `&mut x`, `&raw const x` (expr.operator.borrow). "Even though `&&` is a single token (the lazy 'and' operator), when used in the context of borrow expressions it works as two borrows"
(expr.operator.borrow.and-and-syntax). -/
def borrowIn (env : Env) (tree : Node) : L Expr := do
  let place := env.at tree
  let value ← go.expr env (innerOf tree)
  let isMut := hasSign "mut" tree
  let own := Expr.mk place (if hasSign "raw" tree then .rawBorrow isMut value else .borrow isMut value)
  return if hasSign "&&" tree then .mk place (.borrow false own) else own
end

end Rust.Written
