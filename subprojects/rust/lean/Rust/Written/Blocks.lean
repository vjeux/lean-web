import Rust.Written.Expressions

/-!
# Blocks and statements as they are written (statement, expr.block)

"A statement is a component of a block, which is in turn a component of an outer expression or function." (statement.intro) The macros that stand as statements come first, for they can write
items, variables and other macros for what comes behind them. Then the block has its items, and its statements are read in their order.
-/

namespace Rust.Written

open Grammar Grammar.Reference Lexer Syntax Names

/-- What stands in a block. -/
inductive Entry where
  /-- A `let` statement or an expression, and where it stands. -/
  | tree (own : Node) (env : Env) (hasSemicolon : Bool)
  /-- A macro that is defined here. -/
  | macro (id : MacroId)
  /-- An invocation that isn't expanded yet. -/
  | waiting (own : Node) (env : Env) (slot : Nat) (hasSemicolon : Bool)
  deriving Inhabited

/-- Say that what an expression gives is thrown away. -/
def withSemicolon (entries : List Entry) : List Entry :=
  match entries.getLast? with
  | some (.tree own env _) => entries.dropLast ++ [.tree own env true]
  | some (.waiting own env slot _) => entries.dropLast ++ [.waiting own env slot true]
  | _ => entries

/-- The invocation that an expression is, if it's nothing else. -/
def macroOf? : Node → Option Node
  | .node .Expression [one] | .node .ExpressionWithoutBlock [one] | .node .ExpressionWithoutBlockNoAttrs [one] => macroOf? one
  | .node .MacroInvocation parts => some (.node .MacroInvocation parts)
  | _ => none

/-- The invocation that a macro has matched as a whole expression and written with a semicolon behind it, as in `$e;`. It stands as a statement then, though no text says what becomes of it
(`docs/spec-issues/rust-macros-as-statements.md`). -/
def matchedMacro? : Node → Option Node
  | .node .ExpressionStatement [one, .leaf _] => within one
  | _ => none
where
  within : Node → Option Node
    | .leaf (.fragment .Expression tree) => macroOf? tree
    | .node _ [one] => within one
    | _ => none

/-- "Macros can be declared and used locally inside functions as well, and work similarly" (macro.decl.scope.textual.function-local). Gather the statements of a block: "declaring an item within a statement block restricts its scope to the block containing the statement" (statement.item.scope). Gives the textual scope of
macros behind them, too. `isWritten` says that a macro has written them, whose last invocation can write statements even if it has no semicolon. -/
def gather (isWritten : Bool) : (most : Nat) → Env → List Node → L (List Entry × ScopeId)
  | 0, env, trees => wrong "attributes.limits.recursion_limit.intro" ((trees.head?.map env.at).getD 0)
  | _, env, [] => return ([], env.scope)
  | most + 1, env, tree :: rest => do
    let (own, scope) ← match tree with
      | .leaf (.fragment _ inside) => gather isWritten most env [inside]
      | .node .Statement [.leaf word] => match word with
        | .fragment _ inside => gather isWritten most env [inside]
        /- "Extra semicolons between statements are allowed, but these semicolons do not affect semantics" (expr.block.null-statement). One can stand behind what a macro has matched. -/
        | _ => pure ([], env.scope)
      | .node .Statement [one] => gather isWritten most env [one]
      | .node .Item parts => do
        match ← attributesAt env tree with
        | none => pure ([], env.scope)
        | some attributes =>
          match parts.filter fun part => !isA .OuterAttribute part with
          | [.node .MacroItem [own]] =>
            (checkAttributes env.module env.scope (if isA .MacroRulesDefinition own then .macroRules else .macroStatement) [] attributes : M Unit)
            if isA .MacroRulesDefinition own then
              (modify fun world => { world with inside := env.expansion } : M Unit)
              let scope ← (defineMacro env.module env.scope attributes own : M ScopeId)
              (modify fun world => { world with inside := 0 } : M Unit)
              let entries := match (← getThe World).scopes[scope]! with
                | .macro id _ => [Entry.macro id]
                | _ => []
              pure (entries, scope)
            else
              if (invocationOf own).1.names.any (·.isWord "Self") then wrong "paths.simple.syntax" (env.at own)
              let slot ← (newSlot : M Nat)
              let scope ← (newScope (.expansion slot env.scope) : M ScopeId)
              pure ([.waiting own env slot ((own.leaves.getLast?).any (·.hasText ";"))], scope)
          | _ =>
            (modify fun world => { world with inside := env.expansion } : M Unit)
            let scope ← (collectAll deep env.module .items env.scope [tree] : M ScopeId)
            (modify fun world => { world with inside := 0 } : M Unit)
            pure ([], scope)
      | own => do
        let isThere ← if isA .LetStatement own then (·.isSome) <$> checkedAt env .letStatement own else isCompiled env (.statement false) false own
        if !isThere then pure ([], env.scope)
        else if let some invocation := (if isWritten || isA .Expression own then macroOf? own else none) then
          let slot ← (newSlot : M Nat)
          let scope ← (newScope (.expansion slot env.scope) : M ScopeId)
          pure ([.waiting invocation env slot false], scope)
        else if let some invocation := matchedMacro? own then
          let slot ← (newSlot : M Nat)
          let scope ← (newScope (.expansion slot env.scope) : M ScopeId)
          pure ([.waiting invocation env slot true], scope)
        else pure ([.tree own env (isA .ExpressionStatement own && hasSign ";" own)], env.scope)
    let (others, behind) ← gather isWritten most { env with scope } rest
    let own := match rest.head? with
      /- So it does behind an invocation with braces, whose value is thrown away then (`docs/spec-issues/rust-macros-as-statements.md`). -/
      | some (.node .Statement [.leaf (.token next _ _)]) =>
        if next.text == ";" && (tree.leaves.length == 1 || own.getLast? matches some (.waiting ..)) then withSemicolon own else own
      | _ => own
    return (own ++ others, behind)

/-- Expand the macros of the items that were found, as far as their macros can be found by now: the others can wait for what a statement in front of them writes. Says whether any was expanded. -/
def expandItems : L Bool := do
  let pending := (← getThe World).pending.toList
  let hasMoved ← if pending.isEmpty then pure false else do
    (modify fun world => { world with pending := #[] } : M Unit)
    let (left, hasMoved) ← (expandAll (2 ^ 40) pending #[] false false : M (Array Pending × Bool))
    (modify fun world => { world with pending := left } : M Unit)
    pure hasMoved
  (settleImports : M Unit)
  return hasMoved

/-- Expand the invocations that stand as statements, as far as their macros can be found by now. "A macro … in statement position" gives statements; what it gives last is the value of the block if
it stands there, and no semicolon is behind it. -/
def advance : List Entry → L (List Entry × Bool)
  | [] => return ([], false)
  | entry :: rest => do
    match entry with
    | .waiting own env slot hasSemicolon =>
      let (path, words) := invocationOf own
      match ← (seek env.module env.scope path : M Sought) with
      | .wait | .language _ =>
        let (others, hasMoved) ← advance rest
        return (entry :: others, hasMoved)
      | .found id =>
        let world ← getThe World
        let isOwn := match (world.macros[id]!).body with
          | .builtin name => !["cfg_select", "core_panic", "std_panic", "unreachable"].contains name
          | .rules _ => false
        let done (scope : ScopeId) : L Unit := (modify fun world => { world with slots := world.slots.set! slot (some scope), hasNews := true } : M Unit)
        let entries ← if isOwn then do
            (isSure : M Unit)
            done env.scope
            pure [Entry.tree (.node .MacroInvocation (partsOf own)) env hasSemicolon]
          else do
            let expanded ← expand env path words (env.at own) .Statements
            (isSure : M Unit)
            match expanded with
            | .words [] _ _ => do done env.scope; pure []
            | .words all grammar inside => do
              let trees := partsOf (← readAs inside grammar .Statements all)
              let (entries, scope) ← gather true (trees.length + 400) inside trees
              done scope
              pure (if hasSemicolon then withSemicolon entries else entries)
            | .builtin .. => pure []
        let (others, _) ← advance rest
        return (entries ++ others, true)
    | _ =>
      let (others, hasMoved) ← advance rest
      return (entry :: others, hasMoved)

/-- Go on until no invocation is left. Once none gets on, one is expanded as if those in front of it gave no macro of its name (`expandWhole`). -/
def settled : (most : Nat) → List Entry → L (List Entry)
  | 0, _ => wrong "attributes.limits.recursion_limit.intro" 0
  | most + 1, entries => do
    let hasItems ← expandItems
    let isOpen := entries.any (· matches .waiting ..)
    let left := (← getThe World).pending
    if !isOpen && left.isEmpty then return entries
    let (entries, hasMoved) ← advance entries
    if hasItems || hasMoved then return ← settled most entries
    (speculate : M Unit)
    let hasItems ← expandItems
    let (entries, hasMoved) ← if hasItems then pure (entries, true) else advance entries
    (isSure : M Unit)
    if hasMoved then return ← settled most entries
    if let some own := left[0]? then (refuseOpen own : M Unit)
    match entries.find? (· matches .waiting ..) with
    | some (.waiting own env _ _) => wrong "names.resolution.expansion.unresolved-invocations" (env.at own)
    | _ => return entries

section
variable (go : Read)

/-- "A `let` statement introduces a new set of variables, given by a pattern. The pattern is followed optionally by a type annotation and then either ends, or is followed by an initializer
expression plus an optional `else` block." (statement.let.intro) "Any variables introduced by a variable declaration are visible from the point of declaration until the end of the enclosing block
scope" (statement.let.scope). -/
def letIn (env : Env) (tree : Node) : L (Stmt × List (Ident × LocalId)) := do
  let place := env.at tree
  let parts := (inner tree).filter fun part => !isA .OuterAttribute part
  let some pattern := parts.head? | wrong "statement.let.syntax" place
  let hasType := hasSign ":" tree
  let type ← if hasType then (parts[1]?).mapM (go.type env) else pure none
  let behind := parts.drop (if hasType then 2 else 1)
  let initializer ← if hasSign "=" tree then (behind.head?).mapM (go.expr env) else pure none
  let otherwise ← if hasSign "else" tree then (behind[1]?).mapM (go.block env) else pure none
  let (pattern, bound) ← wholePattern go env pattern
  return (.let pattern type initializer otherwise (hasSign "super" tree), bound)

/-- The statements in their order, and the final operand: "then the final operand is executed, if given" (expr.block.result). -/
def statementsIn (env : Env) : List Entry → (ribs : List Rib) → L (List Stmt × Option Expr)
  | [], _ => return ([], none)
  | entry :: rest, ribs => do
    match entry with
    | .macro id => statementsIn env rest (.macro id :: ribs)
    | .waiting .. => statementsIn env rest ribs
    | .tree own here hasSemicolon =>
      let here := { here with ribs }
      match own with
      | .node .LetStatement _ =>
        let (own, bound) ← letIn go here own
        let (others, result) ← statementsIn env rest (.variables bound :: ribs)
        return (own :: others, result)
      | _ =>
        let tree := match own with
          | .node .ExpressionStatement (one :: _) => one
          | own => own
        let isLast := !hasSemicolon && rest.all (· matches .macro _)
        let value ← go.expr { here with spot := if isLast then .tail else .statement (isA .ExpressionStatement own && hasSign ";" own) } tree
        let isThere := !(value.is matches .absent)
        if isLast then return ([], if isThere then some value else none)
        let (others, result) ← statementsIn env rest ribs
        return (if isThere then .expr value hasSemicolon :: others else others, result)

/-- A block: "a control flow expression and anonymous namespace scope for items and variable declarations" (expr.block.intro). -/
def blockOf (env : Env) (tree : Node) : L Block := do
  let place := env.at tree
  let own := match tree with
    | .leaf (.fragment _ inside) | .node _ [.leaf (.fragment _ inside)] => inside
    | own => own
  let own := if isA .BlockExpression own || isA .BlockExpressionNoInnerAttributes own then own else (below? .BlockExpression own).getD own
  let trees := ((part? .Statements own).map partsOf).getD []
  let hasItems := trees.any fun tree => match tree with
    | .node .Statement [.node .Item _] | .node .Statement [.leaf (.fragment ..)] => true
    | _ => false
  let isNew := ((← getThe World).editionOf (markOf own) env.module).isFrom .e2024
  let (module, ribs) ← if hasItems then do
      let around := (← getThe World).modules[env.module]!
      let id ← (newModule { crate := around.crate, parent := some env.module, name := "", isBlock := true, directory := around.directory, fileDirectory := around.fileDirectory,
                            isInline := around.isInline, hasNoPrelude := around.hasNoPrelude } : M ModId)
      pure (id, .block id :: env.ribs)
    else pure (env.module, env.ribs)
  let env := { env with module, ribs }
  let (entries, _) ← gather false (trees.length + 400) env trees
  let entries ← if hasItems then settled 1000 entries else pure entries
  let (statements, result) ← statementsIn go env entries ribs
  if hasItems then
    let build ← getThe Build
    let hiddenVariables := build.variables.toList.map (·.name.name)
    let hiddenParameters := env.generics.map (·.1.name) ++ env.lifetimes.map (·.1)
    (modify fun world => { world with modules := world.modules.modify module fun own => { own with hiddenVariables, hiddenParameters } } : M Unit)
  return .mk false statements result module isNew place
end

end Rust.Written
