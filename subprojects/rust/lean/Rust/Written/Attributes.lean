import Rust.Written.Macros

/-!
# The attributes of expressions (expr.attr)

"Outer attributes before an expression are allowed only in a few specific cases" (expr.attr.restriction), and inner ones "directly after the opening brace of a block expression" in nearly the
same (expr.block.attributes.inner-attributes). So whoever reads an expression says where it stands.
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

/-- What an expression is for its attributes: a closure and an async block are functions. -/
def expressionTarget (tree : Node) : Target :=
  match unwrappedExpr tree with
  | .node .ClosureExpression _ | .node .AsyncBlockExpression _ => .closure
  | .node .BlockExpression _ | .node .BlockExpressionNoInnerAttributes _ | .node .UnsafeBlockExpression _ | .node .ConstBlockExpression _ => .block
  | .node .MacroInvocation _ => .macroStatement
  | _ => .expression

/-- The attributes in front of an expression, each with where they stand: the way is that of `unwrappedExpr`, and parentheses lead to where none may be. -/
def outerOf (spot : Spot) (tree : Node) : List (Spot × List Attribute) :=
  match tree with
  | .leaf (.fragment _ inside) => outerOf spot inside
  | .node .Expression [one] | .node .ExpressionWithoutBlockNoAttrs [one] | .node .ExpressionWithBlockNoAttrs [one] | .node .OperatorExpression [one] | .node .RangeExpression [one]
  | .node .Statement [one] => outerOf spot one
  | .node .GroupedExpression [_, one, _] => outerOf .nowhere one
  /- What a macro has matched as an expression stays one without parentheses. -/
  | .node .GroupedExpression [one] => outerOf spot one
  | .node .ExpressionStatement (one :: _) => outerOf spot one
  | .node .ExpressionWithoutBlock parts | .node .ExpressionWithBlock parts =>
    let own := attributesOf tree
    (if own.isEmpty then [] else [(if (parts.getLast?).any (isOneOf noAttributes) then .operator else spot, own)]) ++ if h : parts ≠ [] then outerOf spot (parts.getLast h) else []
  | _ => []
termination_by sizeOf tree
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals
    have := List.sizeOf_lt_of_mem (List.getLast_mem h)
    omega

/-- Whether an expression stands in parentheses, which its inner attributes do, too. -/
def isGrouped (tree : Node) : Bool :=
  match tree with
  | .leaf (.fragment _ inside) => isGrouped inside
  | .node .Expression [one] | .node .ExpressionWithoutBlockNoAttrs [one] | .node .ExpressionWithBlockNoAttrs [one] | .node .OperatorExpression [one] | .node .Statement [one] => isGrouped one
  | .node .GroupedExpression [_, _, _] => true
  | .node .GroupedExpression [one] => isGrouped one
  | .node .ExpressionStatement (one :: _) => isGrouped one
  | .node .ExpressionWithoutBlock parts | .node .ExpressionWithBlock parts => if h : parts ≠ [] then isGrouped (parts.getLast h) else false
  | _ => false
termination_by sizeOf tree
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals
    have := List.sizeOf_lt_of_mem (List.getLast_mem h)
    omega

/-- The attributes inside of an expression: of a block of any kind, of the body of a loop, and of a `match` (expr.block.attributes.inner-attributes, expr.match.attributes.inner). -/
def innerAttributesOf (tree : Node) : List Attribute :=
  let own := match tree with
    | .node .ExpressionStatement (one :: _) => unwrappedExpr one
    | .node .Statement [one] => unwrappedExpr one
    | other => unwrappedExpr other
  let ofBlock (parts : List Node) : List Attribute := match parts.getLast? with
    | some (.node .BlockExpression parts) => attributesOf (.node .BlockExpression parts)
    | _ => []
  match own with
  | .node .BlockExpression parts => attributesOf (.node .BlockExpression parts)
  | .node .MatchExpression parts => (attributesOf (.node .MatchExpression parts)).filter (·.isInner)
  | .node .UnsafeBlockExpression parts | .node .ConstBlockExpression parts | .node .AsyncBlockExpression parts => ofBlock parts
  | .node .LoopExpression parts => match parts.getLast? with
    | some (.node _ parts) => ofBlock parts
    | _ => []
  | _ => []

/-- All attributes of an expression, each group with where it stands. -/
def attributesOfExpr (spot : Spot) (tree : Node) : List (Spot × List Attribute) :=
  let outer := outerOf spot tree
  let inside := innerAttributesOf tree
  if inside.isEmpty then outer else outer ++ [(if isGrouped tree then .nowhere else spot, inside)]

/-- Whether an expression is compiled. `isJudged` says whether its attributes are looked at here, too. -/
def isCompiled (env : Env) (spot : Spot) (isJudged : Bool) (tree : Node) : L Bool := do
  let all := attributesOfExpr spot tree
  if all.isEmpty then return true
  let isLibrary := (← crateAt env).isLibrary
  let grammar ← (grammarOfModule env.module : M Ready.Grammar)
  let options := (← crateAt env).options
  let world ← getThe World
  let mut isThere := true
  for (spot, own) in all do
    if !isThere then break
    let place := env.outer.getD ((own.head?.map (·.offset)).getD 0)
    /- "They are never allowed before" these (expr.attr.never-before), not even if a `cfg` takes the expression away. -/
    if spot == .operator && !isLibrary then wrong "expr.attr.never-before" place
    /- `matches!` has an attribute in front of its `match`, wherever it stands. -/
    if isJudged && !isLibrary && !own.all (fun one => (one.path.head?).any (world.isOfLibrary ·.mark)) then
      let rule := if own.all (·.isInner) then "expr.block.attributes.inner-attributes" else "expr.attr.restriction"
      match spot with
      | .nowhere => wrong rule place
      /- No text says that attributes may stand on what a method is called on; `rustc` takes all but `cfg` there (`docs/spec-issues/rust-attributes-of-expressions.md`). -/
      | .receiver => if own.any (·.is "cfg") then wrong rule place
      | _ => pure ()
    match ← (ofChecked (active grammar options own) : M (Option (List Attribute))) with
    | none => isThere := false
    | some these =>
      let allowsTools := match spot with
        | .statement hasSemicolon => hasSemicolon
        | _ => false
      if isJudged then (checkAttributes env.module env.scope (expressionTarget (match tree with
        | .node .ExpressionStatement (one :: _) => one
        | own => own)) [] these allowsTools : M Unit)
  return isThere

end Rust.Written
