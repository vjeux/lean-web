import IsoC.Translate.Expressions

/-!
# Expressions from their productions

Which production of C23 6.5 an expression is read by says which operator it is, and `IsoC.Translate.Expressions` has what that means.
-/

namespace IsoC

open Grammar (Rule)

namespace Translate

/-- The value of an object of a type after an initialization with values that are all known (C23 6.7.2p16). -/
def constantOf (initial : Initial) : Translate (Option Value) := do
  let (profile, tags) := (← profile, ← tags)
  let some values := initial.values.mapM (·.known.value) | return none
  if initial.type.isScalar then return values.head?
  let size := (← extent initial.type).size
  let bytes := (initial.parts.zip values).foldl (fun (bytes : Option (Array Byte)) (part, value) => bytes.bind (writePart profile tags · part value)) (some (Array.replicate size (.value 0)))
  return bytes.map fun bytes => .bytes bytes.toList

/-- All values of an initializer for an object that exists before the program runs are constant expressions or string literals (C23 6.7.11p5). -/
def requireConstant (initial : Initial) : Translate Unit := do
  for value in initial.values do
    if !value.known.isConstant then refuse "6.7.11" 5
    -- C23 6.6p4
    if let some _ := value.known.stop then refuse "6.6" 4

/-- What an object with `constexpr` must have: no atomic, no variably modified, no volatile and no restrict-qualified type, and a value that fits exactly (C23 6.7.2p5/1, 6.7.2p6). -/
def checkConstexpr (type : Ty) (initial : Initial) : Translate Unit := do
  let (profile, tags) := (← profile, ← tags)
  if isForbidden tags deepest type then refuse "6.7.2" 5
  for (part, value) in initial.parts.zip initial.values do
    let known := value.known
    let to := part.type.nonAtomic
    if to.isPointer && known.value ≠ some (nullPointer profile) then refuse "6.7.2" 6
    if let some (from_, before) := value.given then
      let from_ := from_.nonAtomic
      if let some why := before.stop then throw why
      -- C23 6.7.2p6/1 to 6.7.2p6/4
      if to.isInteger && !before.isInteger then refuse "6.7.2" 6
      if to.isArithmetic then
        if !before.isArithmetic && !before.isInteger then refuse "6.7.2" 6
        if to.isReal && !from_.isReal then refuse "6.7.2" 6
        if to.isImaginary && !from_.isImaginary then refuse "6.7.2" 6
        let isDecimal (type : Ty) : Bool := (type.correspondingReal.map (·.isDecimal)).getD false
        if isDecimal from_ && !isDecimal to then refuse "6.7.2" 6
        if let some old := before.value then
          match old, known.value with
          | .integer a, some (.integer b) => if a ≠ b then refuse "6.7.2" 5
          | .floating (.finite _ _ a), some (.floating (.finite _ _ b)) => if isDecimal from_ && a ≠ b then refuse "6.7.2" 6
          -- C23 6.7.2p6/5
          | .floating (.nan _ true _), _ => if !tags.compatible from_.unqualified ((to.correspondingReal.map Ty.floating).getD to) then refuse "6.7.2" 6
          | _, _ => pure ()
          match convertArithmetic profile tags (direction profile (← get).pragmas (if to.isFloating then to else from_)) from_ to old with
          | .ok (some _, flags) => if flags.inexact || flags.overflow || flags.underflow || flags.invalid then refuse "6.7.2" 5
          | _ => refuse "6.7.2" 5
          -- The value of a bit-field, too.
          if let (some width, some (.integer n), some own) := (part.bits, known.value, tags.integer to) then
            let (least, greatest) : Int × Int := if profile.integers.isSigned own then (-(2 ^ (width - 1)), 2 ^ (width - 1) - 1) else (0, 2 ^ width - 1)
            if own ≠ .bool && (n < least || greatest < n) then refuse "6.7.2" 5
where
  isForbidden (tags : Tags) (fuel : Nat) (type : Ty) : Bool :=
    type.isAtomic || type.isVariablyModified || type.qualifiers.isVolatile || type.qualifiers.isRestrict || match fuel, type.nonAtomic with
      | fuel + 1, .record number => ((tags.members number).getD []).any fun member => isForbidden tags fuel member.type
      | fuel + 1, .array element _ => isForbidden tags fuel element
      | _, _ => false

/-- The storage-class specifiers of a list, in their order (C23 6.7.2p1). -/
def storageOf (tree : Tree Rule) : Translate (List String) :=
  (specifiers tree).mapM textOf
where
  specifiers : Tree Rule → List (Tree Rule)
    | .node .storageClassSpecifiers 0 [one] => [one]
    | .node .storageClassSpecifiers _ [list, one] => specifiers list ++ [one]
    | _ => []

/-- A compound literal (C23 6.5.3.6, 6.2.1p8/2, 6.5.3.6p3, 6.5.3.6p4/1 to 6.5.3.6p4/5, 6.5.3.6p5/1 to 6.5.3.6p5/4, 6.5.3.6p6, 6.5.3.6p7/1 to 6.5.3.6p7/3, 6.5.3.6p8, 6.5.3.6p9, 6.6p6/2, 6.5.3.6p2): an object without a name, as its type, its
storage-class specifiers and the scope say. -/
def compoundLiteral (parts : Parts) (storage typeName braces : Tree Rule) : Translate Typed := do
  let storage ← storageOf storage
  -- Here a type name can ask for an alignment, which the object without a name has then (C23 6.7.6p2/1, 6.5.3.6p5/5).
  let (type, asked) ← parts.typeName typeName
  let sizes ← takeSizes
  if type.isVariableLength || type.isFunction then refuse "6.5.3.6" 2
  if !(← isComplete type) && !type.isArray then refuse "6.5.3.6" 2
  let alignment := asked.filter (· ≠ 0)
  if alignment.isSome && storage.contains "register" then refuse "6.7.6" 2
  let scope := (← get).scopes
  let kind : ScopeKind := (scope.head?.map (·.kind)).getD .file
  -- It is valid where a declaration with the same specifiers would be (C23 6.5.3.6p4).
  let allowed := if kind = .file then ["static", "constexpr", "thread_local"] else ["static", "constexpr", "thread_local", "register", "auto"]
  if storage.any fun own => !allowed.contains own then (if storage.any fun own => own = "extern" || own = "typedef" then refuse "6.5.3.6" 4 else undefined "6.5.3.6" 7)
  if storage.contains "thread_local" && kind ≠ .file && !storage.contains "static" then refuse "6.5.3.6" 4
  let isConstexpr := storage.contains "constexpr"
  let type := if isConstexpr then type.qualify { isConst := true } else type
  let initial ← parts.initializer type braces
  -- C23 6.7.6p5
  if let some wanted := alignment then if wanted < (← extent initial.type).alignment then refuse "6.7.6" 5
  if isConstexpr then
    requireConstant initial
    checkConstexpr type initial
  let known ← if isConstexpr then constantOf initial else pure none
  let initial := if isConstexpr then initial.settled else initial
  let object (own : ObjectId) : Expr := .node (.object own initial.type) []
  -- C23 6.5.3.6p10/1
  let canShare := initial.type.qualifiers.isConst && !initial.type.qualifiers.isVolatile && !storage.contains "thread_local"
  -- In the parameters of a prototype there is no object, and nothing is evaluated (C23 6.5.3.6p5).
  if kind = .prototype then return { expr := .node (.stop (.undefined ⟨"6.5.3.6", 5⟩)) [], type := initial.type, isPlace := true, known := { value := known } }
  if kind = .file || storage.contains "static" || (← get).body.isNone then
    requireConstant initial
    let number ← newStatic { name := "", type := initial.type, alignment, isThread := storage.contains "thread_local", canShare }
    let value : Expr := .node (.initialize (.static number) initial.type initial.parts) (initial.values.map (·.expr.early))
    modify fun state => { state with objects := state.objects.modify number ({ · with initializer := some value }) }
    return { expr := object (.static number), type := initial.type, isPlace := true, known := { isStatic := !storage.contains "thread_local", value := known } }
  let number ← newAutomatic { name := "", type := initial.type, alignment, isUntouched := false, canShare }
  let value : Expr := .node (.initialize (.automatic number) initial.type initial.parts) (initial.values.map (·.expr))
  return { expr := behindSizes sizes value, type := initial.type, isPlace := true, isRegister := storage.contains "register", known := { value := known } }

/-- A generic selection (C23 6.5.2.1, 6.5.2p7/1, 6.5.2.1p2/1 to 6.5.2.1p2/6, 6.5.2.1p3/1 to 6.5.2.1p3/3, 6.5.2.1p4/1, 6.5.2.1p4/2): the expression whose type goes with that of the first one, which is not evaluated. -/
def genericSelection (parts : Parts) (controlling : Tree Rule) (list : Tree Rule) : Translate Typed := do
  let type ← unevaluated do return (← valueOf (← parts.expression controlling)).type
  let _ ← takeSizes
  let mut types : List Ty := []
  let mut chosen : Option (Tree Rule) := none
  let mut default : Option (Tree Rule) := none
  let mut others : List (Tree Rule) := []
  for association in associations list do
    match association with
    | .node .genericAssociation 0 [name, _, own] =>
      let other ← plainTypeName parts name
      let _ ← takeSizes
      if !(← isComplete other) || other.isFunction || other.isVariablyModified then refuse "6.5.2.1" 2
      for before in types do
        if ← compatible before other then refuse "6.5.2.1" 2
      types := types ++ [other]
      if ← compatible type other then chosen := some own else others := others ++ [own]
    | .node .genericAssociation _ [_, _, own] =>
      if default.isSome then refuse "6.5.2.1" 2
      default := some own
    | _ => unsupported "6.5.2.1" 1
  -- What isn't chosen is an expression all the same, which nobody evaluates (C23 6.5.2.1p3/4).
  if chosen.isSome then others := others ++ default.toList
  for other in others do
    let _ ← unevaluated (parts.expression other)
  match chosen <|> default with
  | some own => parts.expression own
  | none => refuse "6.5.2.1" 2
where
  associations : Tree Rule → List (Tree Rule)
    | .node .genericAssocList 0 [one] => [one]
    | .node .genericAssocList _ [list, _, one] => associations list ++ [one]
    | _ => []

/-- The arguments of a call, in their order (C23 6.5.3.1p1/2). -/
def argumentsOfCall : Tree Rule → List (Tree Rule)
  | .node .argumentExpressionList 0 [one] => [one]
  | .node .argumentExpressionList _ [list, _, one] => argumentsOfCall list ++ [one]
  | _ => []

/-- The operators of compound assignment in the order of their productions (C23 6.5.17.1p1). -/
def assignmentOperators : List Binary :=
  [.multiply, .divide, .remainder, .add, .subtract, .shiftLeft, .shiftRight, .and, .xor, .or]

/-- C23 6.5, by the productions. A production with one category alone is that (C23 6.2.8p4/1, 6.2.8p6/1, 6.5.1p3/1, 6.5.2p6/1, 6.5.2p6/2, 6.5.3.2p2/1, 6.5.3.2p2/3, 6.5.3.2p3/1, 6.5.3.2p3/2, 6.5.3.3p3/1 to 6.5.3.3p3/3, 6.5.3.4p4/1 to
6.5.3.4p4/3, 6.5.4.4p2/1, 6.5.4.4p2/2, 6.5.4.5p1/1, 6.5.4.5p1/2, 6.5.4.5p3/1, 6.5.4.5p3/2, 6.5.18p2/2, 6.7.7.3p5/4, 6.5.3.2p1, 6.5.3.4p2, 6.5.4.3p2, 6.5.4.4p1). -/
def expressionOf (parts : Parts) (tree : Tree Rule) : Translate Typed := do
  let binary (own : Typed → Typed → Translate Typed) (a b : Tree Rule) : Translate Typed := do
    let a ← parts.expression a
    own a (← parts.expression b)
  match tree with
  | .node .primaryExpression 0 [name] => visit name; identifier (← textOf name)
  | .node .primaryExpression 1 [name] => visit name; constant (← textOf name)
  | .node .primaryExpression 2 [.part at_ _] =>
    visit tree
    let own ← tokenAt at_
    literal (own.text :: own.more)
  -- C23 6.5.2p6: parentheses change nothing.
  | .node .primaryExpression 3 [_, inner, _] => return { ← parts.expression inner with object := none }
  | .node .genericSelection _ [_, _, controlling, _, list, _] => genericSelection parts controlling list
  | .node .postfixExpression 1 [a, _, b, _] =>
    let (a, b) := (← valueOf (← parts.expression a), ← valueOf (← parts.expression b))
    -- C23 6.5.3.2p2/2
    let moved ← if a.type.isPointer then advanced false a b "6.5.3.2" 1 else advanced false b a "6.5.3.2" 1
    visit tree
    indirection moved "6.5.3.2" 1
  | .node .postfixExpression 2 [function, _, list, _] =>
    let name ← match function with
      | .node .postfixExpression 0 [.node .primaryExpression 0 [name]] => textOf name
      | _ => pure ""
    let entity : Option Entity := (← lookup name).map (·.entity)
    let arguments ← match entity with
      -- A type and a designator that don't fit are undefined, and break no constraint (C23 7.21.1p4/8).
      | some (.generic "__iso_offsetof") =>
        tryCatch ((argumentsOfCall list).mapM parts.expression) fun why => match why with | .refused _ => undefined "7.21.1" 4 | why => throw why
      | _ => (argumentsOfCall list).mapM parts.expression
    match entity with
    | some (.generic own) => visit tree; parts.generic own arguments
    | _ =>
      let function ← parts.expression function
      visit tree
      call function arguments (isByName := name ≠ "")
  | .node .postfixExpression 3 [own, _, name] => let own ← parts.expression own; visit name; member own (← textOf name) 1
  | .node .postfixExpression 4 [own, _, name] =>
    let own ← indirection (← valueOf (← parts.expression own)) "6.5.3.4" 2
    visit name
    member own (← textOf name) 2
  | .node .postfixExpression 5 [own, _] => increment false true (← parts.expression own)
  | .node .postfixExpression 6 [own, _] => increment true true (← parts.expression own)
  | .node .compoundLiteral _ [_, storage, name, _, braces] => visit tree; compoundLiteral parts storage name braces
  | .node .unaryExpression 1 [_, own] => increment false false (← parts.expression own)
  | .node .unaryExpression 2 [_, own] => increment true false (← parts.expression own)
  | .node .unaryExpression 3 [operator, operand] =>
    let own ← parts.expression operand
    visit tree
    match ← textOf operator with
    | "&" => addressOf own
    | "*" => indirection (← valueOf own) "6.5.4.3" 2
    | sign => unary sign (← valueOf own)
  | .node .unaryExpression 4 [_, operand] =>
    let own ← unevaluated (parts.expression operand)
    if own.bits.isSome then refuse "6.5.4.5" 1
    -- Only an array with a variable length is evaluated (C23 6.5.4.5p2/4).
    if own.type.isVariableLength then
      let _ ← takeSizes
      let own ← parts.expression operand
      sizeOfType own.type fun size => .comma (.node .forget [own.expr]) size
    else
      let sizes ← takeSizes
      return perhaps sizes (← sizeOfType own.type id)
  | .node .unaryExpression 5 [_, _, name, _] =>
    let type ← plainTypeName parts name
    let sizes ← takeSizes
    if type.isVariableLength then sizeOfType type (behindSizes sizes) else return perhaps sizes (← sizeOfType type id)
  | .node .unaryExpression 6 [_, _, name, _] =>
    let type ← unevaluated (plainTypeName parts name)
    let _ ← takeSizes
    let element := elementOf deepest type
    if type.isFunction || type.isVoid || !(← isComplete element) then refuse "6.5.4.5" 1
    return .integer (← extent element).alignment (.integer (← profile).integers.sizes)
  | .node .castExpression 1 [_, name, _, operand] =>
    let type ← plainTypeName parts name
    let sizes ← takeSizes
    let own ← parts.expression operand
    visit tree
    cast type sizes own
  | .node .multiplicativeExpression way [a, _, b] => binary (multiplicative (match way with | 1 => .multiply | 2 => .divide | _ => .remainder)) a b
  | .node .additiveExpression way [a, _, b] => binary (additive (if way = 1 then .add else .subtract)) a b
  | .node .shiftExpression way [a, _, b] => binary (shift (if way = 1 then .shiftLeft else .shiftRight)) a b
  | .node .relationalExpression way [a, _, b] => binary (relational (match way with | 1 => .less | 2 => .greater | 3 => .lessEqual | _ => .greaterEqual)) a b
  | .node .equalityExpression way [a, _, b] => binary (equality (if way = 1 then .equal else .unequal)) a b
  | .node .andExpression 1 [a, _, b] => binary (bitwiseOperator .and) a b
  | .node .exclusiveOrExpression 1 [a, _, b] => binary (bitwiseOperator .xor) a b
  | .node .inclusiveOrExpression 1 [a, _, b] => binary (bitwiseOperator .or) a b
  | .node .logicalAndExpression 1 [a, _, b] => binary (logical true) a b
  | .node .logicalOrExpression 1 [a, _, b] => binary (logical false) a b
  | .node .conditionalExpression 1 [test, _, a, _, b] =>
    let test ← parts.expression test
    let a ← parts.expression a
    conditional test a (← parts.expression b)
  | .node .assignmentExpression 1 [place, .node .assignmentOperator way _, value] =>
    let place ← parts.expression place
    let value ← parts.expression value
    visit tree
    match way with
    | 0 => simpleAssignment place value
    | way + 1 =>
      let operator := assignmentOperators.getD way .add
      compoundAssignment operator place value false "6.5.17.3" (if operator = .add || operator = .subtract then 1 else 2)
  | .node .expression 1 [a, _, b] =>
    -- C23 6.5.18p2
    let a ← discarded (← parts.expression a)
    let b ← valueOf (← parts.expression b)
    return { b with expr := .comma (.node .forget [a]) b.expr, known := {}, bits := none }
  | .node _ _ [inner] => parts.expression inner
  | _ => unsupported "6.5.1" 1
where
  /-- C23 6.5.4.4 -/
  unary (sign : String) (own : Typed) : Translate Typed := do
    let (profile, tags) := (← profile, ← tags)
    if sign = "!" then
      let own ← condition own "6.5.4.4" 1
      let known := folded [own] .int fun values => .ok (truthValue (!(values.any (isTrue profile))))
      if let (some value, true) := (known.value, known.isConstant) then return { expr := .done (.value value), type := .int, known }
      return { expr := .node (.truth true) [own.expr], type := .int, known }
    if sign = "~" then
      if !own.type.isInteger then refuse "6.5.4.4" 1
    else if !own.type.isArithmetic then refuse "6.5.4.4" 1
    let own ← promoted own
    if sign = "+" then return { own with isPlace := false, object := none }
    let operator : Unary := if sign = "~" then .complement else .negate
    let result ← operated (.unary operator own.held) [own] own.type fun values => match values with
      | [x] => unaryValue profile tags operator own.held x
      | _ => unsupported "6.5.4.4" 3
    return { result with wider := own.wider }
  /-- What an array is made of in the end (C23 6.5.4.5p3/3). -/
  elementOf (fuel : Nat) (type : Ty) : Ty :=
    match fuel, type with
    | fuel + 1, .array element _ => elementOf fuel element
    | _, own => own

end Translate

end IsoC
