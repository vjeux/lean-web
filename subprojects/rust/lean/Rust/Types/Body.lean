import Rust.Types.Infer

/-!
# A body with its types, and what is asked once they are known

"If there are any remaining integer type variables that have not been unified with a concrete integer type, perform integer type fallback by unifying them with `i32`" (types-and-traits.fls_X8kLC7JwiF0A), and then
obligations and the patterns of each `match` are looked at.
-/

namespace Rust.Types

open Names Written Syntax

/-- A body whose types were found: the types of its variables, its expression, and what the variables of inference stand for. -/
structure Typed where
  value : TExpr
  params : List (Option LocalId) := []
  count : Nat := 0
  vars : Array (VarKind × Option Typ) := #[]
  deriving Inhabited

/-! ## Patterns that match everything

"The patterns of all match arms without a match arm guard taken together shall exhaustively match the subject expression's type" (expressions.fls_e02um1gb89d0). A pattern is read as what it asks of a value, and a list
of them matches everything if it does so for each first thing that there can be. -/

/-- What a pattern asks. -/
inductive Asked where
  /-- Nothing. -/
  | any
  | bool (value : Bool)
  /-- One value of a type that has more than patterns can name: a number, a sign, a text. -/
  | one (value : String)
  | tuple (parts : List Asked)
  | either (these : List Asked)
  deriving Inhabited

/-- What a pattern asks, if that is written. -/
def askedOf : (most : Nat) → Pat → Option Asked
  | 0, _ => none
  | most + 1, own => match own.is with
    | .wildcard | .variable _ _ _ none => some .any
    | .variable _ _ _ (some inner) => askedOf most inner
    | .literal _ (.bool value) _ => some (.bool value)
    | .literal isNegative value _ => some (.one s!"{isNegative} {reprStr value}")
    | .any these => (these.mapM (askedOf most)).map .either
    | .tuple parts => if parts.any (·.is matches .rest) then none else (parts.mapM (askedOf most)).map .tuple
    | _ => none

/-- A row with its first `either` taken apart. -/
def spread : (most : Nat) → List Asked → List (List Asked)
  | most + 1, .either these :: rest => these.flatMap fun one => spread most (one :: rest)
  | _, row => [row]

/-- Whether rows of patterns match every row of values: "The patterns of all match arms without a match arm guard taken together shall exhaustively match the subject expression's type" (expressions.fls_e02um1gb89d0), and "bool is a primitive data type that can take on one of two values, called true and false" (type.bool.intro), and a tuple has its parts. -/
def coversAll : (most : Nat) → (width : Nat) → List (List Asked) → Option Bool
  | 0, _, _ => none
  | _, 0, rows => some !rows.isEmpty
  | most + 1, width + 1, rows => do
    let rows := rows.flatMap (spread 1000)
    let firsts := rows.filterMap List.head?
    let others := rows.filterMap fun row => match row with
      | .any :: rest => some rest
      | _ => none
    let withBool (value : Bool) := rows.filterMap fun row => match row with
      | .any :: rest => some rest
      | .bool own :: rest => if own == value then some rest else none
      | _ => none
    if let some parts := firsts.findSome? fun own => match own with
      | .tuple parts => some parts.length
      | _ => none then
      let rows := rows.filterMap fun row => match row with
        | .any :: rest => some (List.replicate parts .any ++ rest)
        | .tuple own :: rest => some (own ++ rest)
        | _ => none
      coversAll most (parts + width) rows
    else if firsts.any (· matches .bool _) then return (← coversAll most width (withBool true)) && (← coversAll most width (withBool false))
    else coversAll most width others

/-- Whether arms match every value of a type, where that is written. Of a type without values nothing has to be matched, which isn't written yet. -/
def isExhaustive? (type : Typ) (arms : List (Pat × Bool)) : Option Bool := do
  let isWritten := match type with
    | .bool | .int _ | .float _ | .char => true
    | .tuple parts => parts.all fun one => one.isScalar
    | _ => false
  if !isWritten then none
  let rows ← (arms.filter fun one => !one.2).mapM fun one => askedOf 1000 one.1
  coversAll 100000 1 (rows.map ([·]))

/-- Whether an implementation is for a type, with the types that its parameters stand for; nothing if that isn't known. `ask` says whether these have the traits that it asks of them: "Bounds on an item must be satisfied when
using the item" (bound.satisfaction). -/
def isFor? (ask : Typ → ItemId → I (Option Bool)) (declared : Declared) (type : Typ) (args : List Typ) : I (Option Bool) := do
  let .impl generics _ _ _ (some (.trait _ _ _ _ trait)) of := declared | return some false
  let these ← argumentsFor generics []
  let of := (← typeOf deep of).with these
  if !(← mayBe of type) then return some false
  let asked := (← givenTypes deep trait).map (·.with these)
  let before ← get
  let fits ← unifies 0 of type
  let fitsArgs ← if asked.isEmpty || args.isEmpty then pure true else do
    let mut all := true
    for (one, other) in asked.zip args do if !(← unifies 0 one other) then all := false
    pure all
  let bounds := generics.params.toList.zipIdx.flatMap fun (param, i) => param.bounds.filterMap fun own => match own with
    | .trait _ false _ id _ => some (generics.before + i, id)
    | _ => none
  let mut found := if generics.wheres.isEmpty then some true else none
  if fits && fitsArgs then
    for (i, trait) in bounds do
      match these[i]? with
      | some one => match ← ask (settled (← get).vars deep one) trait with
        | some true => pure ()
        | some false => found := some false
        | none => if found == some true then found := none
      | none => if found == some true then found := none
  set before
  return if fits && fitsArgs then found else some false

/-- The traits of operators (expr.negate.results, expr.arith-logic.behavior, expr.cmp.behavior): a type has one by an implementation alone. -/
def operatorTraits : List (List String) :=
  [["ops", "Not"], ["ops", "Neg"], ["cmp", "PartialEq"], ["cmp", "PartialOrd"]] ++
    [BinaryOp.add, .sub, .mul, .div, .rem, .and, .or, .xor, .shl, .shr].flatMap fun op => (traitOf op).1 :: ((traitOfAssigning? op).map (·.1)).toList

/-- Whether a type implements a trait, as far as that is written: "Like all primitives, the boolean type implements the traits `Clone`, `Copy`, `Sized`, `Send`, and `Sync`" (type.bool.traits), and any type what an
implementation says of it. -/
def implements? : (most : Nat) → (type : Typ) → (trait : ItemId) → (args : List Typ) → I (Option Bool)
  | 0, _, _, _ => return none
  | most + 1, type, trait, args => do
  let world := (← get).world
  if type.isScalar && (ofPrimitives world).contains trait then return some true
  let isPlain := match type with
    | .data .. | .never | .tuple [] => true
    | type => type.isScalar
  if !isPlain then return none
  /- Which types have the traits that the language implements by itself isn't written yet, nor what an alias of traits asks. -/
  /- "A common trait implemented by all function pointers." (core::marker::FnPtr) -/
  if traitOfLibrary? world ["marker", "FnPtr"] == some trait then return some false
  let own := world.items[trait]!
  let isOperator := operatorTraits.any fun names => traitOfLibrary? world names == some trait
  if (own.attributes.any (·.is "lang") && !isOperator) || !(own.kind matches .trait _) then return none
  let mut isOpen := false
  for id in world.implementations do
    match ← declaredOf id with
    | some declared =>
      if let .impl _ false _ _ (some (.trait _ _ _ own _)) _ := declared then
        if own == trait then
          match ← isFor? (implements? most · · []) declared type args with
          | some true => return some true
          | some false => pure ()
          | none => isOpen := true
    | none => isOpen := true
  if isOpen then return none
  match ← declaredOf trait with
  | some (.trait _ _ _ false) => return some false
  | _ => return none

/-- "Any time new type information is derived during type inference, the tool attempts to resolve all outstanding obligations and propagate any resulting type information via type unification."
(types-and-traits.fls_9dSltJ6U98Fo/2) "If insufficient type information is available at the time an obligation is introduced, it may be deferred to be resolved later." (types-and-traits.fls_9dSltJ6U98Fo/1) So a number without a suffix has the only numeric type that implements the trait, if there is one. -/
def propagate (one : Obligation) : I Unit := do
  let .var id ← head one.type | return
  let kind ← kindOf id
  let isOne (own : Typ) : Bool := match own with
    | .int _ => kind == .integer
    | .float _ => kind == .float
    | _ => false
  let mut found : List Typ := []
  for impl in (← get).world.implementations do
    if let some (.impl _ false _ _ (some (.trait _ _ _ own _)) of) ← declaredOf impl then
      if own == one.trait then
        let of ← typeOf deep of
        if isOne of then found := of :: found
  if let [only] := found then assign id only

/-- Whether a type has a variable that nothing has found out. -/
def hasOpen (vars : Array (VarKind × Option Typ)) : (most : Nat) → Typ → Bool
  | 0, _ => false
  | most + 1, own => match walk (vars.size + 1) vars own with
    | .var id => (vars[id]?).any (·.1 == .any)
    | .tuple parts | .data _ parts | .function _ parts => parts.any (hasOpen vars most)
    | .array of _ | .slice of | .reference _ of | .pointer _ of => hasOpen vars most of
    | _ => false

/-- What is asked when the types are known. -/
def finish : I Unit := do
  for one in (← get).obligations.reverse do propagate one
  let own ← get
  /- "If there are any remaining global type variables that have not been unified with a concrete type, raise a static error." (types-and-traits.fls_Tx4Sx4Qy8y2d) Nobody knows that as long as something in the body isn't
  written yet. -/
  if own.opens.isEmpty then
    for (place, rule, types) in own.leftOpen.reverse do
      if types.any (hasOpen own.vars deep) then refuse rule place
  for (place, type) in own.negated.reverse do
    if let .int ⟨_, false⟩ := settled own.vars deep type then refuse "expr.negate.results" place
  for one in own.matchings.reverse do
    if isExhaustive? (settled own.vars deep one.type) one.arms == some false then refuse "expressions.fls_e02um1gb89d0" one.place
  for one in own.obligations.reverse do
    let type := settled own.vars deep one.type
    if (← implements? 20 type one.trait (one.args.map (settled own.vars deep))) == some false then refuse one.rule one.place

/-- The type that the body of an item has to have, and those of its parameters. "The expected type of a function body is the return type of the function." (types-and-traits.fls_RJIeW597XRvS) "The expected type of the
expression of a constant initializer is the type specified by the type ascription of the related constant" (types-and-traits.fls_5d4hw3gj4w4n), and "The expected type of the expression of a static initializer is the type
specified by the type ascription of the related static" (types-and-traits.fls_qlovdtcj1v1b). -/
def expectedOf (id : ItemId) : I (Option (Typ × List Typ)) := do
  match ← declaredOf id with
  | some (.function _ own) => if own.isAsync then return none else return some (← typeOf deep own.result, ← own.params.mapM (typeOf deep))
  | some (.const _ type) | some (.static type _) => return some (← typeOf deep type, [])
  | _ => return none

/-- Find the types of a body. -/
def bodyTyped (id : ItemId) (own : Body) : I (Option Typed) := do
  let some (result, params) ← expectedOf id | return none
  /- "The initializer of" a constant and of a static is a const context (const-eval.const-context.init), and "The body of a const function may only use constant expressions" (const-eval.const-fn.body-restriction). "By
  default, the body of an unsafe function is also considered to be an unsafe block" (unsafe.block.fn-body). -/
  let (isConst, isUnsafe) ← match ← declaredOf id with
    | some (.function _ own) => pure (own.isConst, own.isUnsafe)
    | some (.const ..) | some (.static ..) => pure (true, false)
    | _ => pure (false, false)
  modify fun state => { state with isConst, isUnsafe, leftOpen := [], negated := [], module := (state.world.items[id]!).parent }
  modify fun state => { state with result, locals := .replicate own.variables.size .unknown, vars := #[], breaks := [], broken := [], isDiverging := false, mayDiverge := false, obligations := [], matchings := [], opens := [] }
  for (one, type) in own.params.zip params do pattern deep one type
  let value ← expr 10000 own.value (some result)
  modify fun state => { state with leftOpen := state.leftOpen ++ [(own.value.offset, "types-and-traits.fls_Tx4Sx4Qy8y2d", state.locals.toList)] }
  finish
  let names := own.params.map fun one => match one.is with
    | .variable id none _ none => some id
    | _ => none
  return some { value, params := names, count := own.variables.size, vars := (← get).vars }

end Rust.Types
