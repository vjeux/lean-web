import Shaders.Wgsl.Check.Attribute
import Shaders.Wgsl.Check.Names

/-!
# Statements

What WGSL §7, §9 and §10 ask of the statements of a function, and what each of them is when its names and types are known. A `for` and a `while` are
the loops that §9.4.4 and §9.4.5 say.
-/

namespace Shaders.Wgsl

/-- Where a `break` or a `continue` would go. -/
inductive Exit where
  /-- There is no statement that it could leave or go on with. -/
  | nowhere
  | allowed
  /-- Out of the `continuing` statement that it is in. -/
  | outOfContinuing
deriving DecidableEq, Repr

/-- What is around a statement. -/
structure Around where
  env : Env
  returns : Option Ty
  «break» : Exit := .nowhere
  «continue» : Exit := .nowhere
  isInContinuing : Bool := false

/-! ## Declarations in a function (§7) -/

/-- Put a name into the innermost scope. -/
def declareLocal (env : Env) (name : Name) (is : Object) : Check Env :=
  match env.locals with
  | [] => return { env with locals := [[(name.text, is)]] }
  | scope :: rest =>
    if (scope.lookup name.text).isSome then reject name.place (.declaredTwice name.text)
    else return { env with locals := ((name.text, is) :: scope) :: rest }

/-- The next number for a parameter, a value or a variable. -/
def fresh : Check Nat := do
  let notes ← get
  set { notes with next := notes.next + 1 }
  return notes.next

/-- Whether a declaration can have an effective-value-type, by the table of §7. -/
def isDeclarable (Γ : Types) (form : DeclarationForm) (t : Ty) : Bool :=
  Gen.declarations.any fun d => d.form = form && d.types.any fun classes => classes.all (Γ.isIn t)

/-- “Each such declaration must have an explicitly specified type or an initializer.” The effective-value-type is “The declared type, if explicitly
specified. Otherwise, if the initializer expression has type T: For a const declaration, the effective-value-type is T itself. For a override,
let, or var declaration, the effective-value-type is the concretization of T.” -/
def checkInitializer (env : Env) (name : Name) (type : Option Expr) (initializer : Option Expr) (isConst : Bool) :
    Check (Ty × Option Typed) := do
  let declared ← type.mapM (checkType env)
  let value ← initializer.mapM (checkExpr { env with isConst })
  match declared, value with
  | some t, none => return (t, none)
  | some t, some e => return (t, ← e.as env t .initializerType)
  | none, some e =>
    let e ← if isConst then pure e else e.concrete env
    return (e.type, some e)
  | none, none => reject name.place .typeMissing

/-- A declaration in a function, with the scope behind it. -/
def checkBinding (env : Env) (b : Binding) : Check (Env × List Command) := do
  let place := b.name.place
  match b.keyword with
  | .const =>
    let (t, e) ← checkInitializer env b.name b.type b.initializer true
    let some e := e | reject place .initializerMissing
    if e.kind ≠ .constant then reject e.place .initializerNotConst
    if !isDeclarable env.types .const t then reject place .declaredType
    return (← declareLocal env b.name (.constant t (e.value.map Value.settled) e.origin), [])
  | .«let» =>
    let (t, e) ← checkInitializer env b.name b.type b.initializer false
    let some e := e | reject place .initializerMissing
    let isHandle : Bool := env.types.isIn t .texture || env.types.isIn t .sampler
    if !isDeclarable env.types .«let» t ∧ !(env.types.features.profile.namesHandles ∧ isHandle) then reject place .declaredType
    let n ← fresh
    let lets := if env.types.features.profile.seesConstants then (n, e.term.seen env.lets) :: env.lets else []
    if env.types.features.profile.hidesConstants ∧ e.kind = .constant then modify fun notes => { notes with hidden := e.origin.key :: notes.hidden }
    return (← declareLocal { env with lets } b.name (.value n t), [.bind n e.term])
  | .var template =>
    -- “Specifying the function address space is optional.”
    match template with
    | none => pure ()
    | some all => match ← checkTemplate env all with
      | [.enumerant (.space .function)] => pure ()
      | [.enumerant (.space .function), .enumerant (.access _)] => reject place .accessWritten
      | .enumerant (.space _) :: _ => reject place .addressSpace
      | _ => reject place .variableTemplate
    let (t, e) ← checkInitializer env b.name b.type b.initializer false
    if !isStoreType env.types .function .read_write t then reject place .declaredType
    let n ← fresh
    return (← declareLocal env b.name (.variable (.«local» n) .function t .read_write), [.declare n t (e.map (·.term))])
  | .override => reject place .declaredType

/-! ## Assignments (§9.2, §9.3) -/

/-- The rule of §9.2 or §9.3 that applies to a statement, with what its sides are converted to. -/
def chooseAssignment (env : Env) (place : Place) (pick : AssignmentForm → Option (List String)) (sides : List Typed) :
    Check (List Fit) := do
  let facts := sides.map Typed.fact
  let all := Gen.assignments.flatMap fun rule => match pick rule.form with
    | none => []
    | some names =>
      let q : Asked := { types := env.types, place := .other, facts, names := names.zipIdx, subject := none }
      (q.askAll rule.premises.length rule.premises ⟨[], []⟩).filterMap (·.candidate rule.name facts.length .allTypes)
  match resolve env.types facts all with
  | .ok c => return c.choices
  | .error _ => reject place .assignment

/-- The IndexList of a swizzle view: which components of the vector in memory it has, also where it is formed from another view (§8.6.2). -/
def Term.viewed? : Term → Option (List Nat)
  | .swizzle of indices _ => some (match of.viewed? with
    | some inner => indices.filterMap fun i => inner[i]?
    | none => indices)
  | _ => none

/-- “The indices in IndexList must be all distinct from each other.” -/
def Term.hasDistinctParts (t : Term) : Bool := t.viewed?.all fun indices => indices.eraseDups.length = indices.length

def checkAssign (env : Env) (place : Place) (left right : Typed) : Check Command := do
  let choices ← chooseAssignment env place (fun | .assign a b => some [a, b] | _ => none) [left, right]
  let [first, second] := choices | reject place .assignment
  let left ← left.to env first
  let right ← right.to env second
  if !left.term.hasDistinctParts then reject place .sameComponent
  return .assign left.term right.term

/-- `e1 += e2`: “The type requirements, semantics, and behavior of each statement is defined as if the compound assignment expands as in the following
table”, to `e1 = e1 + (e2)`. “The reference type for e1 must have a read_write access mode.” -/
def checkUpdate (env : Env) (place : Place) (left : Typed) (operator : String) (right : Typed) : Check Command := do
  let some (_, operator) := Gen.compoundAssignments.find? (·.1 = operator) | reject place .assignment
  let store ← match left.type with
    | .ref _ store (.is .read_write) => pure store
    | .swizzle _ s _ kept => pure (.vec kept s)
    | _ => reject place .assignment
  let sum ← checkBinary env place operator (← left.to env ⟨store, 0, true⟩) right
  let .assign first _ ← checkAssign env place left sum | reject place .assignment
  match sum.term with
  | .binary _ _ right t => return .update first operator right t
  | _ => reject place .assignment

/-- “An increment statement adds 1 to the contents of a variable. A decrement statement subtracts 1 from the contents of a variable.” -/
def checkStep (env : Env) (place : Place) (left : Typed) (isUp : Bool) : Check Command := do
  let _ ← chooseAssignment env place (fun
    | .increment r => if isUp then some [r] else none
    | .decrement r => if isUp then none else some [r]
    | _ => none) [left]
  match left.type with
  | .ref _ (.scalar s) _ =>
    return .update left.term (if isUp then "+" else "-") (.constant (.scalar s) (.scalar s (.ofInt 1))) (.scalar s)
  | _ => reject place .assignment

/-! ## Control flow (§9.4) -/

/-- “The expression in each if and else if clause must be of bool type.” -/
def checkCondition (env : Env) (e : Expr) : Check Term := do
  return (← (← checkExpr env e).as env (.scalar .bool) .conditionNotBool).term

/-- §9.5: a call where no value is needed. -/
def checkCallStatement (env : Env) (e : Expr) : Check Command := do
  match e with
  | .call callee template arguments =>
    let own ← template.mapM (checkTemplate env)
    let c ← checkCall env callee own (← checkAll env arguments)
    if c.mustUse then reject c.place (.unusedResult c.name)
    return .call c.term
  | e => reject e.place .noRule

/-- Whether an expression begins with a parenthesis. -/
def Expr.beginsWithParen : Expr → Bool
  | .paren .. => true
  | .binary _ _ left _ => left.beginsWithParen
  | .dot base _ => base.beginsWithParen
  | .index _ base _ => base.beginsWithParen
  | _ => false

/-- Whether one goes on behind the parenthesis that closes the first one. -/
def Expr.goesOn (e : Expr) : Bool := e.beginsWithParen && !(e matches .paren ..)

/-- “A const assertion statement is an assertion that produces a shader-creation error if the expression evaluates to false.” -/
def checkAssert (env : Env) (place : Place) (condition : Expr) : Check Unit := do
  -- docs/disagreements.md, `wgsl/parentheses-behind-const-assert`.
  if env.types.features.profile.closesAssertions ∧ condition.goesOn then reject place .assertNotConst
  let e ← (← checkExpr { env with isConst := true } condition).as env (.scalar .bool) .conditionNotBool
  if e.kind ≠ .constant then reject place .assertNotConst
  match e.value with
  | some (.scalar _ (.bool holds isSure)) =>
    if !isSure then noteChoice place
    if !holds then throw { place, why := .assertFailed, isChoice := !isSure }
  | _ => reject place .assertNotConst

/-- The type of a `switch`: “the selector expression and all case selector expressions must be of the same concrete integer scalar type.” One that is
abstract is converted to that of the others, or to its concretization if there are no others. -/
def selectorType (env : Env) (place : Place) (all : List Typed) : Check Ty := do
  let concrete ← all.mapM fun e => match e.type with
    | .scalar .abstractInt => pure none
    | .scalar .i32 | .scalar .u32 => pure (some e.type)
    | .ref _ (.scalar .i32) _ => pure (some (.scalar .i32))
    | .ref _ (.scalar .u32) _ => pure (some (.scalar .u32))
    | _ => reject e.place .selectorType
  let _ := env
  match concrete.filterMap id with
  | [] => return .scalar .i32
  | t :: rest => if rest.all (· = t) then return t else reject place .selectorType

mutual
/-- Whether a statement can go on with the loop that it is in. -/
def Stmt.continues : Stmt → Bool
  | .«continue» _ => true
  | .«if» _ _ _ body none => body.continues
  | .«if» _ _ _ body (some rest) => body.continues || rest.continues
  | .switch _ _ _ _ clauses => anyClause clauses
  | .compound body => body.continues
  | _ => false

def Block.continues : Block → Bool
  | .mk _ _ statements => anyStmt statements

def anyStmt : List Stmt → Bool
  | [] => false
  | s :: rest => s.continues || anyStmt rest

def anyClause : List Clause → Bool
  | [] => false
  | .mk _ _ body :: rest => body.continues || anyClause rest
end

/-- “A continue statement must not be placed such that it would transfer control past a declaration used in the targeted continuing statement.” -/
def checkContinues (used : List String) : (hasContinue : Bool) → List Stmt → Check Unit
  | _, [] => pure ()
  | hasContinue, s :: rest => do
    match s with
    | .declare b => if hasContinue ∧ used.contains b.name.text then reject b.name.place (.continuePast b.name.text)
    | _ => pure ()
    checkContinues used (hasContinue || s.continues) rest

/-- `if !(condition) { break; }`, if there is a condition. -/
def leaving : Option Term → List Command
  | none => []
  | some condition => [.«if» (.unary "!" condition (.scalar .bool)) [.«break»] []]

/-- A new scope. -/
def Around.inside (a : Around) (env : Env) : Around := { a with env := { env with locals := [] :: env.locals } }

mutual
/-- Statements in their order, with the scope behind the last one. -/
def checkStmts (a : Around) : List Stmt → Check (Env × List Command)
  | [] => return (a.env, [])
  | s :: rest => do
    let (env, first) ← checkStmt a s
    let (env, others) ← checkStmts { a with env } rest
    return (env, first ++ others)

/-- “A compound statement is a brace-enclosed sequence of zero or more statements. When a declaration is one of those statements, its identifier is in
scope from the start of the next statement until the end of the compound statement.” -/
def checkBlock (a : Around) : Block → Check (Env × List Command)
  | .mk attributes _ statements => do
    let env ← withFilters a.env attributes
    checkStmts (a.inside env) statements

/-- A statement, with the scope behind it. -/
def checkStmt (a : Around) : Stmt → Check (Env × List Command)
  | .empty => return (a.env, [])
  | .declare b => checkBinding a.env b
  | .compound body => do return (a.env, [.block (← checkBlock a body).2])
  | .assert place condition => do checkAssert a.env place condition; return (a.env, [])
  | .call e => do return (a.env, [← checkCallStatement a.env e])
  | .assign place left operator right => do
    let left ← checkExpr a.env left
    let right ← checkExpr a.env right
    if operator = "=" then return (a.env, [← checkAssign a.env place left right])
    else return (a.env, [← checkUpdate a.env place left operator right])
  | .phony place right => do
    let e ← checkExpr a.env right
    match ← chooseAssignment a.env place (fun | .phony e => some [e] | _ => none) [e] with
    | [target] => return (a.env, [.phony (← e.to a.env target).term])
    | _ => reject place .assignment
  | .increment place left => do return (a.env, [← checkStep a.env place (← checkExpr a.env left) true])
  | .decrement place left => do return (a.env, [← checkStep a.env place (← checkExpr a.env left) false])
  | .discard _ => return (a.env, [.discard])
  | .«return» place value => do
    if a.isInContinuing then reject place .returnFromContinuing
    match value, a.returns with
    | none, none => return (a.env, [.«return» none])
    | some e, some t => return (a.env, [.«return» (some (← (← checkExpr a.env e).as a.env t .returnValue).term)])
    | _, _ => reject place .returnValue
  | .«break» place => match a.«break» with
    | .allowed => return (a.env, [.«break»])
    | .nowhere => reject place .breakPlace
    | .outOfContinuing => reject place .breakFromContinuing
  | .«continue» place => match a.«continue» with
    | .allowed => return (a.env, [.«continue»])
    | .nowhere => reject place .continuePlace
    | .outOfContinuing => reject place .continueFromContinuing
  | .«if» attributes _ condition body otherwise => do
    let env ← withFilters a.env attributes
    let a' := { a with env }
    let condition ← checkCondition env condition
    let (_, yes) ← checkBlock a' body
    let no ← match otherwise with
      | none => pure []
      | some s => (checkStmt a' s).map (·.2)
    return (a.env, [.«if» condition yes no])
  | .switch attributes place selector bodyAttributes clauses => do
    let env ← withFilters a.env attributes
    let selector ← checkExpr env selector
    let all ← checkSelectors env clauses
    let t ← selectorType env place (selector :: all.flatten.filterMap id)
    let selector ← selector.as env t .selectorType
    let inner ← withFilters env bodyAttributes
    let bodies ← checkClauses { a with env := inner, «break» := .allowed } clauses
    -- “Each switch statement must have exactly one default clause.”
    if (all.flatten.filter (·.isNone)).length ≠ 1 then reject place .defaultClause
    let values ← all.mapM fun selectors => selectors.mapM fun
      | none => pure none
      | some e => do
        let e ← e.as env t .selectorType
        match e.value with
        | some (.scalar s (.int n low high)) => pure (some (n, some (.scalar s (.int n low high))))
        | _ => reject e.place .selectorNotConst
    let numbers := values.flatten.filterMap id
    let unsure := (numbers.filterMap (·.2)).find? (!·.isSure)
    let same := numbers.find? fun (n, _) => (numbers.filter (·.1 = n)).length > 1
    refuseFor place unsure same.isSome (.sameSelector ((same.map (·.1)).getD 0))
    let values := values.map (·.map (·.map (·.1)))
    return (a.env, [.switch selector.term ((values.zip bodies).map fun (selectors, body) => .mk selectors body)])
  | .loop attributes _ (.mk bodyAttributes _ statements) continuing => do
    let env ← withFilters (← withFilters a.env attributes) bodyAttributes
    let inner : Around := { a.inside env with «break» := .allowed, «continue» := .allowed }
    let (env, body) ← checkStmts inner statements
    match continuing with
    | none => return (a.env, [.loop body [] none])
    | some (.mk _ last breakIf) =>
      checkContinues (last.mentions [] ++ (breakIf.map Expr.mentions).getD []) false statements
      let around : Around := { inner with env, «break» := .outOfContinuing, «continue» := .outOfContinuing, isInContinuing := true }
      let (env, last) ← checkBlock around last
      let condition ← breakIf.mapM (checkCondition env)
      return (a.env, [.loop body last condition])
  | .«for» attributes _ initializer condition update (.mk bodyAttributes _ statements) => do
    -- “The scope of a declaration in the initializer extends to the end of the loop body.” By these words it ends where that of a declaration in the body ends, and two of one name would be an error (§5). The
    -- conformance suite has such a loop, and runs it (`docs/spec-issues/wgsl-names-in-a-for-loop.md`): the body has a scope of its own.
    let env ← withFilters a.env attributes
    let outer := a.inside env
    let (env, first) ← match initializer with
      | none => pure (outer.env, [])
      | some s => checkStmt outer s
    let check ← condition.mapM (checkCondition env)
    -- “If update_part is non-empty, it becomes a continuing statement at the end of the loop construct.”
    let last ← match update with
      | none => pure []
      | some s => (checkStmt { outer with env } s).map (·.2)
    let inner : Around := { a.inside (← withFilters env bodyAttributes) with «break» := .allowed, «continue» := .allowed }
    let (_, body) ← checkStmts inner statements
    return (a.env, [.block (first ++ [.loop (leaving check ++ body) last none])])
  | .«while» attributes _ condition (.mk bodyAttributes _ statements) => do
    let env ← withFilters a.env attributes
    let check ← checkCondition env condition
    let inner : Around := { a.inside (← withFilters env bodyAttributes) with «break» := .allowed, «continue» := .allowed }
    let (_, body) ← checkStmts inner statements
    return (a.env, [.loop (leaving (some check) ++ body) [] none])

/-- The selectors of all clauses. -/
def checkSelectors (env : Env) : List Clause → Check (List (List (Option Typed)))
  | [] => return []
  | .mk _ selectors _ :: rest => do
    let first ← selectors.mapM fun
      | none => pure none
      | some e => do
        let e ← checkExpr env e
        if e.kind ≠ .constant then reject e.place .selectorNotConst
        return some e
    return first :: (← checkSelectors env rest)

def checkClauses (a : Around) : List Clause → Check (List (List Command))
  | [] => return []
  | .mk _ _ body :: rest => do return (← checkBlock a body).2 :: (← checkClauses a rest)

end

end Shaders.Wgsl
