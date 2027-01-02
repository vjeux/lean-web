import Rust.Types.Tree

/-!
# Which type each expression has (types-and-traits, "Type Inference")

"Recursively process all expressions and statements in the type inference root in program order" (types-and-traits.fls_XYY1U9h9HlAa). An expression can have an expected type, and breaks the rule that says so when it
has another one. Where a rule isn't written yet the type is `unknown`.
-/

namespace Rust.Types

open Names Written Syntax

/-- Run something, and name this rule if it fails. -/
def under {α : Type} (rule : String) (own : I α) : I α := fun state => match own state with
  | .error (_, place) => .error (rule, place)
  | found => found

/-- Say that what comes next isn't reached. -/
def diverge : I Unit := modify fun own => { own with isDiverging := true }

/-- Run something that may not be reached, and say whether it diverges. -/
def aside {α : Type} (own : I α) : I (α × Bool) := do
  let before := (← get).isDiverging
  let found ← own
  let after := (← get).isDiverging
  modify fun own => { own with isDiverging := before }
  return (found, after)

/-- The type of two branches: "Least upper bound coercion" finds "the common type of multiple if expression branches" (types-and-traits.fls_da4w32rsrwxc, fls_zi5311z1w7re). -/
def join (place : Nat) (one other : Typ) : I Typ := do
  match ← head one, ← head other with
  | .never, other => return other
  | one, .never => return one
  | one, other =>
    coerce place other one
    return one

/-- The traits that the language knows by name, among those of the library. -/
def traitOfLibrary? (world : World) (names : List String) : Option ItemId :=
  match libraryPath? world .type names with
  | some (.item id, _) => some id
  | _ => none

/-- "Like all primitives, the boolean type implements the traits `Clone`, `Copy`, `Sized`, `Send`, and `Sync`." (type.bool.traits) -/
def ofPrimitives (world : World) : List ItemId :=
  [["clone", "Clone"], ["marker", "Copy"], ["marker", "Sized"], ["marker", "Send"], ["marker", "Sync"]].filterMap (traitOfLibrary? world)

/-- The obligations of a generic item: "Generic functions and types with a `T: Trait` bounds can be used with `Ty` being used for `T`." (bound.satisfaction) -/
def oblige (place : Nat) (generics : Written.Generics) (args : List Typ) : I Unit := do
  let traits (bounds : List Bound) : List ItemId := bounds.filterMap fun own => match own with
    | .trait _ false _ id _ => some id
    | _ => none
  let ofParams := generics.params.toList.zipIdx.flatMap fun (param, i) => (traits param.bounds).map fun trait => (generics.before + i, trait)
  let ofClauses := generics.wheres.flatMap fun own => match own with
    | .type _ (.path (.resolved (.typeParam index _) _ [])) bounds => (traits bounds).map (index, ·)
    | _ => []
  for (index, trait) in ofParams ++ ofClauses do
    if let some type := args[index]? then modify fun own => { own with obligations := { type, trait, place } :: own.obligations }

/-- Which operators a primitive type has, by the tables of the two sections: `Integer`, `bool`, `Floating Point` (expr.arith-logic.behavior). -/
def hasOperator (op : BinaryOp) : Typ → Bool
  | .int _ => true
  | .bool => op == .and || op == .or || op == .xor
  | .float _ => [BinaryOp.add, .sub, .mul, .div, .rem].contains op
  | _ => false

/-- A type of a literal (expr.literal). -/
def typeOfLiteral (type : LiteralType) : I Typ := do
  match type with
  /- "Values of this type may be created using a literal expression using the keywords `true` and `false` corresponding to the value of the same name." (type.bool.literal) -/
  | .bool => return .bool
  | .char => return .char
  | .int kind => return .int kind
  | .float width => return .float width
  | .str => return .reference false .str
  | .bytes count => return .reference false (.array (.int ⟨8, false⟩) count)
  /- "If the token has no suffix, the expression's type is determined by type inference" (expr.literal.int.infer). -/
  | .someInt => fresh .integer
  | .someFloat => fresh .float
  | .cStr => unwritten "expr.literal.c-string.type"

/-- "The expected type of a pattern is the type the pattern is being matched against." (patterns.fls_cma5t8waon0x) Gives the type of each variable. -/
def pattern : (most : Nat) → Pat → Typ → I Unit
  | 0, _, _ => return
  | most + 1, own, type => do
    let keep (id : LocalId) (type : Typ) : I Unit := modify fun own => { own with locals := own.locals.set! id type }
    match own.is, ← head type with
    | .wildcard, _ | .rest, _ => return
    | .variable id none _ inner, type =>
      keep id type
      if let some inner := inner then pattern most inner type
    | .variable id (some isMut) _ inner, type =>
      keep id (.reference isMut type)
      if let some inner := inner then pattern most inner type
    /- A pattern that is no reference can be matched against one (patterns.ident.binding.default-mode). -/
    | _, .reference .. => discard (unwritten "patterns.ident.binding.default-mode")
    | .literal _ _ kind, type => unify deep own.offset (← typeOfLiteral kind) type
    | .tuple parts, .tuple types =>
      if parts.length == types.length && parts.all (fun one => !(one.is matches .rest)) then
        for (one, type) in parts.zip types do pattern most one type
      else discard (unwritten "patterns.tuple.intro")
    | .any these, type => for one in these do pattern most one type
    | _, _ => discard (unwritten "patterns.intro")

/-- The item that a path of values leads to, with the types that its last segment gives. -/
def valueAt (place : Nat) (ref : Ref) (own : List Segment) : I TExpr := do
  match ref with
  | .item id => match ← kindOfItem id, ← declaredOf id with
    | .const, some (.const _ type) => return .mk place (← typeOf deep type) (.const id)
    | .static, some (.static type _) => return .mk place (← typeOf deep type) .isOpen
    | .function, some (.function generics _) => return .mk place (.function id (← argumentsFor generics (← givenTypes deep own))) .isOpen
    | _, _ => opened "expr.path.intro" place
  | .ctor id => match ← declaredOf id with
    | some (.data generics #[one]) =>
      let args ← argumentsFor generics (← givenTypes deep own)
      if (← kindOfItem id) matches .struct then
        return .mk place (if one.shape == .unit then .data id args else .function id args) (if one.shape == .unit then .data id [] else .isOpen)
      opened "expr.path.intro" place
    | _ => opened "expr.path.intro" place
  | _ => opened "expr.path.intro" place

/-- A name behind a primitive type: "associated items … are not in scope" by their names alone, and a path `T::name` finds those of the type and of traits (names.scopes.associated-items.scope). If nothing that could be
meant has the name there is none: "constructors are not associated to the type (e.g. `bool::true`)" (type.bool.use-in-lazy-operator/3). -/
def associatedOf (place : Nat) (type : Typ) (name : String) : I TExpr := do
  if !type.isScalar then return ← opened "names.resolution.type-relative" place
  let world := (← get).world
  for own in world.items do
    if own.name.name == name then
      if let some owner := own.owner then
        match (world.items[owner]!).kind with
        | .impl => match ← declaredOf owner with
          | some (.impl _ _ _ _ _ of) => match ← head (← typeOf deep of) with
            | .param _ | .unknown | .var _ => return ← opened "names.resolution.type-relative" place
            | of => if reprStr of == reprStr type then return ← opened "names.resolution.type-relative" place
          | _ => return ← opened "names.resolution.type-relative" place
        | .trait _ | .traitAlias => return ← opened "names.resolution.type-relative" place
        | _ => continue
  refuse "names.scopes.associated-items.scope" place

mutual
/-- The type of an expression, which may be coerced to the expected one: "If the expression is a coercion site or a coercion-propagating expression, the type derived via type inference may be coerced to the expected
type." (types-and-traits.fls_J6ydUCCJp1Sn) -/
def expr : (most : Nat) → Expr → Option Typ → I TExpr
  | 0, own, _ => opened "expr.intro" own.offset
  | most + 1, own, expected => do
    let found ← plain most own expected
    if let some wanted := expected then coerce own.offset found.type wanted
    return found
termination_by structural most => most

def exprs : (most : Nat) → List Expr → I (List TExpr)
  | most + 1, one :: rest => return (← expr most one none) :: (← exprs most rest)
  | _, _ => return []
termination_by structural most => most

/-- An operand that has to have this type by the rule that says so. -/
def operand : (most : Nat) → (rule : String) → Expr → Typ → I TExpr
  | 0, _, own, _ => opened "expr.intro" own.offset
  | most + 1, rule, own, wanted => do
    let found ← expr most own none
    under rule (coerce own.offset found.type wanted)
    return found
termination_by structural most => most

/-- The values that go to parameters or fields of these types: "The value being coerced is the actual parameter, and it is coerced to the type of the formal parameter." (coerce.site.argument) -/
def valuesFor : (most : Nat) → List Expr → List Typ → I (List TExpr)
  | most + 1, one :: rest, type :: types => return (← expr most one (some type)) :: (← valuesFor most rest types)
  | most + 1, one :: rest, [] => return (← expr most one none) :: (← valuesFor most rest [])
  | _, _, _ => return []
termination_by structural most => most

def plain : (most : Nat) → Expr → Option Typ → I TExpr
  | 0, own, _ => opened "expr.intro" own.offset
  | most + 1, own, expected => do
    let place := own.offset
    let node (type : Typ) (is : TIs) : I TExpr := return .mk place type is
    match own.is with
    | .literal value type =>
      node (← typeOfLiteral type) (match value with
        | .bool value => .bool value
        | .char value => .char value
        | .int value => .int value
        | _ => .isOpen)
    | .local id => node (((← get).locals[id]?).getD .unknown) (.local id)
    | .path (.resolved (.primitive name) _ [one]) => match primitive? name with
      | some type => associatedOf place type one.name.name
      | none => opened "names.resolution.type-relative" place
    | .path (.resolved ref segments []) => valueAt place ref segments
    /- "`!` | Bitwise NOT | Logical NOT" and "`-` | Negation* | | Negation", where "Only for signed integer types" (expr.negate.results). -/
    | .not of =>
      let of ← expr most of none
      let type ← head of.type
      match type with
      | .bool | .int _ => node type (.not of)
      | .var id => if (← kindOf id) == .integer then node type (.not of) else opened "expr.negate.results" place
      | _ => if type.isScalar then refuse "expr.negate.results" place else opened "expr.negate.results" place
    | .negate of =>
      let of ← expr most of none
      let type ← head of.type
      match type with
      | .int ⟨_, true⟩ | .float _ => node type .isOpen
      | .var id => if [VarKind.integer, .float].contains (← kindOf id) then node type .isOpen else opened "expr.negate.results" place
      | _ => if type.isScalar then refuse "expr.negate.results" place else opened "expr.negate.results" place
    /- "The operators `||` and `&&` may be applied to operands of boolean type" (expr.bool-logic.intro), which is that of "the operands in lazy boolean operator expressions" (type.bool.use-in-lazy-operator/1). The right one is only evaluated if the left one doesn't decide (expr.bool-logic.conditional-evaluation). -/
    | .lazy isAnd left right =>
      let left ← operand most "expr.bool-logic.intro" left .bool
      let (right, _) ← aside (operand most "expr.bool-logic.intro" right .bool)
      node .bool (.lazy isAnd left right)
    | .binary op left right => binary most place op left right
    | .if condition consequent alternative _ =>
      /- "Condition operands must be either an Expression with a boolean type or a conditional `let` match" (expr.if.condition), so that is the type of "the condition operand in if expressions and while expressions"
      (type.bool.use-in-condition/1). -/
      let condition ← operand most "expr.if.condition" condition .bool
      branches most place condition consequent alternative expected
    | .let own scrutinee =>
      let scrutinee ← expr most scrutinee none
      pattern deep own scrutinee.type
      node .bool .isOpen
    | .block label own => block most place label own expected
    | .constant own => block most place none own expected
    | .loop id body => loop most place id body
    | .match scrutinee arms =>
      let scrutinee ← expr most scrutinee none
      /- "The patterns of all match arms without a match arm guard taken together shall exhaustively match the subject expression's type." (expressions.fls_e02um1gb89d0) -/
      modify fun own => { own with matchings := { place, type := scrutinee.type, arms := arms.map fun | .mk own condition _ => (own, condition.isSome) } :: own.matchings }
      let before := (← get).isDiverging
      let (type, isDiverging) ← armsOf most place scrutinee.type arms expected .never true
      modify fun own => { own with isDiverging := before || isDiverging }
      node type .isOpen
    /- "A `return` expression is diverging and has a type of `!`." (expr.return.diverging) -/
    | .return value =>
      let wanted := (← get).result
      match value with
      | some value => discard (expr most value (some wanted))
      | none => unify deep place .unit wanted
      diverge
      node .never .isOpen
    /- "A `break` expression is diverging and has a type of `!`." (expr.loop.break.diverging) "A `break` without an expression is equivalent to `break ()`." (expr.loop.break-value.implicit-value) -/
    | .break id value =>
      let wanted := ((← get).breaks.lookup id).getD .unknown
      match value with
      | some value => discard (expr most value (some wanted))
      | none => coerce place .unit wanted
      modify fun own => { own with broken := id :: own.broken }
      diverge
      node .never .isOpen
    | .continue _ =>
      diverge
      node .never .isOpen
    | .tuple items =>
      let wanted ← match expected with
        | some wanted => match ← head wanted with
          | .tuple types => pure types
          | _ => pure []
        | none => pure []
      /- "Each sub-expression is a coercion site to the respective type" (coerce.site.tuple), and has that type then. -/
      let isWanted := wanted.length == items.length
      let items ← valuesFor most items (if isWanted then wanted else [])
      node (.tuple (if isWanted then wanted else items.map (·.type))) (.tuple items)
    | .array items =>
      let of ← match expected with
        | some wanted => match ← head wanted with
          | .array of _ => pure of
          | _ => fresh
        | none => fresh
      let items ← valuesFor most items (items.map fun _ => of)
      node (.array of items.length) (.array items)
    | .index of by' =>
      let of ← expr most of none
      let by' ← expr most by' none
      match ← head of.type, ← head by'.type with
      /- "Array and slice-typed values can be indexed by writing a square-bracket-enclosed expression of type `usize` (the index) after them." (expr.array.index.array) -/
      | .array type _, .int _ | .array type _, .var _ | .slice type, .int _ | .slice type, .var _ =>
        under "expr.array.index.array" (unify deep place by'.type (.int ⟨0, false⟩))
        node type (.index of by')
      | _, _ => opened "expr.array.index.trait" place
    | .field of name =>
      let of ← expr most of none
      match ← head of.type with
      | .tuple types => match (name.name.toNat?).bind fun i => (types[i]?).map (·, i) with
        | some (type, i) => node type (.field of i)
        | none => opened "expr.tuple-index.result" place
      | .data item args => match ((← fieldsOf item args).getD []).zipIdx.find? (·.1.1 == name.name) with
        | some ((_, type), i) => node type (.field of i)
        | none => opened "expr.field.intro" place
      | _ => opened "expr.field.intro" place
    | .struct (.resolved (.item id) segments []) fields .none =>
      let some (.data generics _) ← declaredOf id | opened "expr.struct.intro" place
      let args ← argumentsFor generics (← givenTypes deep segments)
      let some types ← fieldsOf id args | opened "expr.struct.intro" place
      let values ← valuesFor most (fields.map fun | .mk _ value => value) (fields.map fun | .mk name _ => (types.lookup name.name).getD .unknown)
      let numbers := fields.filterMap fun | .mk name _ => types.findIdx? (·.1 == name.name)
      node (.data id args) (if numbers.length == fields.length then .data id (numbers.zip values) else .isOpen)
    | .call function arguments => call most place function arguments
    /- "An assignment expression is inferred by unifying the type of its assignee operand with the type of its value operand" (types-and-traits.fls_SZmiJjI43fQL), and its type is `()` (expr.assign.evaluation). -/
    | .assign to value =>
      let to ← expr most to none
      discard (expr most value (some to.type))
      node .unit .isOpen
    | .assignWith _ to value =>
      discard (expr most to none)
      discard (expr most value none)
      node .unit .isOpen
    | .cast of to =>
      discard (expr most of none)
      node (← typeOf deep to) .isOpen
    | .borrow isMut of =>
      let of ← expr most of none
      node (.reference isMut of.type) .isOpen
    | .method receiver _ arguments =>
      discard (exprs most (receiver :: arguments))
      opened "expr.method.intro" place
    | _ => opened "expr.intro" place
termination_by structural most => most

/-- Operators with two operands, which evaluate both. -/
def binary : (most : Nat) → (place : Nat) → BinaryOp → Expr → Expr → I TExpr
  | 0, place, _, _, _ => opened "expr.arith-logic.intro" place
  | most + 1, place, op, left, right => do
    let left ← expr most left none
    let right ← expr most right none
    let isPrimitive (type : Typ) : I Bool := do
      match type with
      | .var id => return [VarKind.integer, .float].contains (← kindOf id)
      | type => return type.isScalar
    let (one, other) := (← head left.type, ← head right.type)
    let areBoth := (← isPrimitive one) && (← isPrimitive other)
    /- "The type of the expression is `bool`." (types-and-traits.fls_YppNCEPMYqWJ) -/
    if op.isComparison then
      if areBoth then
        under "expr.cmp.behavior" (unify deep place other one)
        return .mk place .bool (.binary op left right)
      return .mk place .bool .isOpen
    if !areBoth then return ← opened "expr.arith-logic.behavior" place
    if op == .shl || op == .shr then return .mk place one .isOpen
    /- Each line of the table is about two operands of one type. -/
    under "expr.arith-logic.behavior" (unify deep place other one)
    let type ← head one
    if !(type matches .var _) && !hasOperator op type then refuse "expr.arith-logic.behavior" place
    return .mk place type (.binary op left right)
termination_by structural most => most

/-- "An `if` expression must have the same type in all situations" (expr.if.type), and has `()` "if no block is evaluated" (expr.if.result). "An `if` expression diverges if either the condition expression diverges or
if all arms diverge." (expr.if.diverging) -/
def branches : (most : Nat) → (place : Nat) → TExpr → Expr → Option Expr → Option Typ → I TExpr
  | 0, place, _, _, _, _ => opened "expr.if.intro" place
  | most + 1, place, condition, consequent, alternative, expected => do
    match alternative with
    | none =>
      let (consequent, _) ← aside (operand most "expr.if.type" consequent .unit)
      return .mk place .unit (.if condition consequent none)
    | some alternative =>
      let (consequent, one) ← aside (expr most consequent expected)
      let (alternative, other) ← aside (expr most alternative expected)
      if one && other then diverge
      let type ← under "expr.if.type" (join place consequent.type alternative.type)
      return .mk place type (.if condition consequent (some alternative))
termination_by structural most => most

/-- The type of all arms, "the least upper bound of the individual match arms" (expr.match.type), and whether all diverge (expr.match.diverging). -/
def armsOf : (most : Nat) → (place : Nat) → (scrutinee : Typ) → List Arm → Option Typ → (sofar : Typ) → (isDiverging : Bool) → I (Typ × Bool)
  | most + 1, place, scrutinee, .mk own condition body :: rest, expected, sofar, isDiverging => do
    /- "The scrutinee expression and the patterns must have the same type." (expr.match.scrutinee-constraint) -/
    under "expr.match.scrutinee-constraint" (pattern deep own scrutinee)
    if let some condition := condition then discard (aside (operand most "expr.match.guard.condition" condition .bool))
    let (body, one) ← aside (expr most body expected)
    let type ← under "expr.match.type" (join place sofar body.type)
    armsOf most place scrutinee rest expected type (isDiverging && one)
  | _, _, _, _, _, sofar, isDiverging => return (sofar, isDiverging)
termination_by structural most => most

/-- "A `loop` expression without an associated `break` expression is diverging and has type `!`" (expr.loop.infinite.diverging), and with one it "must have type compatible with the value of the `break` expression(s)"
(expr.loop.infinite.break). `while c { … }` is written as `loop { if c { … } else break }`. -/
def loop : (most : Nat) → (place : Nat) → LabelId → Block → I TExpr
  | 0, place, _, _ => opened "expr.loop.intro" place
  | most + 1, place, id, body => do
    let type ← fresh
    modify fun own => { own with breaks := (id, type) :: own.breaks }
    let (_, _) ← aside (match body with
      | .mk false [] (some (.mk _ (.if condition inside (some (.mk _ (.break _ none))) _))) _ _ _ => do
        /- "Condition operands must be either an Expression with a boolean type or a conditional `let` match." (expr.loop.while.condition) -/
        discard (operand most "expr.loop.while.condition" condition .bool)
        discard (operand most "expr.loop.while.eval" inside .unit)
        modify fun own => { own with broken := id :: own.broken }
        unify deep place type .unit
      | own => discard (block most place none own (some .unit)))
    if (← get).broken.contains id then return .mk place type .isOpen
    diverge
    return .mk place .never .isOpen
termination_by structural most => most

/-- "When a block contains a final operand, the block has the type and value of that final operand." (expr.block.value-trailing-expr) Without one it "has unit type and unit value" (expr.block.value-no-trailing-expr),
or, if it diverges, "has the never type" (expr.block.value-diverges-no-trailing-expr). -/
def block : (most : Nat) → (place : Nat) → Option LabelId → Block → Option Typ → I TExpr
  | 0, place, _, _, _ => opened "expr.block.intro" place
  | most + 1, place, label, .mk _ statements result _ _ _, expected => do
    let type ← fresh
    if let some id := label then modify fun own => { own with breaks := (id, type) :: own.breaks }
    let statements ← statementsOf most statements
    let found : TExpr ← match result with
      | some own =>
        let own ← expr most own expected
        pure (TExpr.mk place own.type (.block statements (some own)))
      | none =>
        let own ← get
        let type := if own.isDiverging then Typ.never else if own.mayDiverge then .unknown else .unit
        if let some wanted := expected then under "expr.block.value-no-trailing-expr" (coerce place type wanted)
        pure (TExpr.mk place type (.block statements none))
    match label with
    | some id =>
      if (← get).broken.contains id then
        coerce place found.type type
        modify fun own => { own with isDiverging := false }
        return .mk place type .isOpen
      return found
    | none => return found
termination_by structural most => most

def statementsOf : (most : Nat) → List Stmt → I (List TStmt)
  | most + 1, one :: rest => do
    let own ← match one with
      | .let own type initializer otherwise _ =>
        /- "If the let statement has a type ascription, unify that type with the type of the pattern." (types-and-traits.fls_Kv0dzoMODtdy) -/
        let type ← match type with
          | some type => some <$> typeOf deep type
          | none => pure none
        let value ← initializer.mapM fun value => expr most value type
        let type ← match type, value with
          | some type, _ => pure type
          | none, some value => pure value.type
          | none, none => fresh
        pattern deep own type
        if let some otherwise := otherwise then discard (aside (block most own.offset none otherwise (some .never)))
        pure (match own.is with
          | .variable id none _ none => TStmt.let (some id) value
          | .wildcard => TStmt.let none value
          | _ => TStmt.expr (.mk own.offset .unknown .isOpen))
      | .expr own true => TStmt.expr <$> expr most own none
      /- "When the trailing semicolon is omitted, the result must be type `()`." (statement.expr.constraint-block) -/
      | .expr own false => TStmt.expr <$> operand most "statement.expr.constraint-block" own .unit
    return own :: (← statementsOf most rest)
  | _, _ => return []
termination_by structural most => most

/-- "The number of argument operands shall be equal to the number of fields or function parameters of the callee type." (expressions.fls_jTMQa6AJSMpE) -/
def call : (most : Nat) → (place : Nat) → Expr → List Expr → I TExpr
  | 0, place, _, _ => opened "expr.call.intro" place
  | most + 1, place, function, arguments => do
    let function ← expr most function none
    let other : I TExpr := do
      discard (exprs most arguments)
      opened "expr.call.trait" place
    match ← head function.type with
    | .function id args =>
      let (params, result, isVariadic, generics?) ← match ← declaredOf id with
        | some (.function generics own) =>
          if own.isAsync || generics.before != 0 || own.selfParam.isSome then return ← other
          pure (← own.params.mapM (typeOf deep), ← typeOf deep own.result, own.isVariadic, some generics)
        | some (.data _ #[_]) => match ← fieldsOf id args with
          | some fields => pure (fields.map (·.2), Typ.data id args, false, none)
          | none => return ← other
        | _ => return ← other
      let isRight := arguments.length == params.length || (isVariadic && params.length ≤ arguments.length)
      if !isRight then refuse "expressions.fls_jTMQa6AJSMpE" place
      let arguments ← valuesFor most arguments (params.map (·.with args))
      if let some generics := generics? then
        oblige place generics args
        let result := result.with args
        if (← head result) matches .never then diverge
        return .mk place result (.call id args arguments)
      return .mk place result (.data id (arguments.zipIdx.map fun (own, i) => (i, own)))
    | _ => other
termination_by structural most => most

end

end Rust.Types
