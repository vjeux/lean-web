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

/-- What a type is in the end, in all its parts. "If a type to be inferred is only unified with diverging expressions, then that type will be inferred to be `!`." (divergence.fallback) The FLS has the unit type for it
(types-and-traits.fls_l1G52a0qqEes), and the Reference holds. -/
def settled (vars : Array (VarKind × Option Typ)) : (most : Nat) → Typ → Typ
  | 0, _ => .unknown
  | most + 1, own =>
    match walk (vars.size + 1) vars own with
    | .var id => match vars[id]? with
      | some (.integer, _) => .int ⟨32, true⟩
      | some (.float, _) => .float 64
      | some (.diverging, _) => .never
      | _ => .unknown
    | .tuple parts => .tuple (parts.map (settled vars most))
    | .array of length => .array (settled vars most of) length
    | .slice of => .slice (settled vars most of)
    | .data item args => .data item (args.map (settled vars most))
    | .function item args => .function item (args.map (settled vars most))
    | .reference isMut to => .reference isMut (settled vars most to)
    | .pointer isMut to => .pointer isMut (settled vars most to)
    | own => own

/-- Which of the two values of `bool` a pattern matches; nothing if that isn't written yet. -/
def boolsOf : (most : Nat) → Pat → Option (List Bool)
  | 0, _ => none
  | most + 1, own => match own.is with
    | .wildcard => some [false, true]
    | .variable _ _ _ none => some [false, true]
    | .variable _ _ _ (some inner) => boolsOf most inner
    | .literal _ (.bool value) _ => some [value]
    | .any these => (these.mapM (boolsOf most)).map List.flatten
    | _ => none

/-- "The patterns of all match arms without a match arm guard taken together shall exhaustively match the subject expression's type" (expressions.fls_e02um1gb89d0): a `bool` "can take on one of two values, called true and
false" (type.bool.intro). Other types aren't written yet. -/
def isExhaustive? (type : Typ) (arms : List (Pat × Bool)) : Option Bool :=
  match type with
  | .bool =>
    let found : Option (List (List Bool)) := (arms.filter fun one => !one.2).mapM fun one => boolsOf 1000 one.1
    found.map fun all => [false, true].all all.flatten.contains
  | _ => none

/-- Whether a type implements a trait, as far as that is written: "Like all primitives, the boolean type implements the traits `Clone`, `Copy`, `Sized`, `Send`, and `Sync`" (type.bool.traits), and any type what an
implementation says of it. -/
def implements? (type : Typ) (trait : ItemId) : I (Option Bool) := do
  let world := (← get).world
  if !type.isScalar then return none
  if (ofPrimitives world).contains trait then return some true
  /- Which types have the other traits that the language knows, `lang` in the library's source, isn't written yet, nor what an alias of traits asks. -/
  let own := world.items[trait]!
  if own.attributes.any (·.is "lang") || !(own.kind matches .trait _) then return none
  for id in world.implementations do
    match ← declaredOf id with
    | some (.impl _ isNegative _ _ (some (.trait _ _ _ own _)) of) =>
      if own == trait && !isNegative then
        match ← head (← typeOf deep of) with
        | .param _ | .unknown | .var _ => return none
        | of => if reprStr of == reprStr type then return some true
    | some (.impl _ _ _ _ none _) => pure ()
    | _ => return none
  match ← declaredOf trait with
  | some (.trait _ _ _ false) => return some false
  | _ => return none

/-- "Any time new type information is derived during type inference, the tool attempts to resolve all outstanding obligations and propagate any resulting type information via type unification."
(types-and-traits.fls_9dSltJ6U98Fo) So a number without a suffix has the only numeric type that implements the trait, if there is one. -/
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

/-- What is asked when the types are known. -/
def finish : I Unit := do
  for one in (← get).obligations.reverse do propagate one
  let own ← get
  for one in own.matchings.reverse do
    if isExhaustive? (settled own.vars deep one.type) one.arms == some false then refuse "expressions.fls_e02um1gb89d0" one.place
  for one in own.obligations.reverse do
    if (← implements? (settled own.vars deep one.type) one.trait) == some false then refuse "bound.satisfaction" one.place

/-- The type that the body of an item has to have, and those of its parameters. "The expected type of a function body is the return type of the function" (types-and-traits.fls_RJIeW597XRvS), and of a constant or a static
it is the one that it's declared with (fls_5d4hw3gj4w4n, fls_qlovdtcj1v1b). -/
def expectedOf (id : ItemId) : I (Option (Typ × List Typ)) := do
  match ← declaredOf id with
  | some (.function _ own) => if own.isAsync then return none else return some (← typeOf deep own.result, ← own.params.mapM (typeOf deep))
  | some (.const _ type) | some (.static type _) => return some (← typeOf deep type, [])
  | _ => return none

/-- Find the types of a body. -/
def bodyTyped (id : ItemId) (own : Body) : I (Option Typed) := do
  let some (result, params) ← expectedOf id | return none
  modify fun state => { state with result, locals := .replicate own.variables.size .unknown, vars := #[], breaks := [], broken := [], isDiverging := false, mayDiverge := false, obligations := [], matchings := [], opens := [] }
  for (one, type) in own.params.zip params do pattern deep one type
  let value ← expr 10000 own.value (some result)
  finish
  let names := own.params.map fun one => match one.is with
    | .variable id none _ none => some id
    | _ => none
  return some { value, params := names, count := own.variables.size, vars := (← get).vars }

end Rust.Types
