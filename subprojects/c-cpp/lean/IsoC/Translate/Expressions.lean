import IsoC.Translate.Parts

/-!
# Expressions

C23 6.5: what each operator asks of its operands, which conversions it makes, and what it is in the core. A constraint that is broken stops with its paragraph.
-/

namespace IsoC

open Grammar (Rule)


namespace Translate

/-! ## Operators -/

/-- What an operator gives for operands that are known at translation time, and what kind of constant expression that is: an integer or an arithmetic one where all operands are. -/
def folded (operands : List Typed) (type : Ty) (compute : List Value → Except Stop Value) : Known :=
  let known := operands.map (·.known)
  let result : Option (Except Stop Value) := (known.mapM fun (own : Known) => own.value).map compute
  { isInteger := type.isInteger && known.all (·.isInteger)
    isArithmetic := known.all (·.isArithmetic)
    isExtended := known.all (·.isConstant) && known.any (·.isExtended)
    value := result.bind fun own => own.toOption
    stop := match result with
      | some (.error why) => some why
      | _ => known.findSome? (·.stop) }

/-- An operator with its operands. What is known already is computed here, unless the program looks at the floating-point environment, for which it is computed when it is evaluated (C23 F.8.4p1). -/
def operated (operator : Operator) (operands : List Typed) (type : Ty) (compute : List Value → Except Stop Value) : Translate Typed := do
  let known := folded operands type compute
  let isLate := (← get).pragmas.accesses && (type.isFloating || operands.any (·.type.isFloating))
  match known.value with
  | some value => if !isLate then return { expr := .done (.value value), type, known }
  | none => pure ()
  return { expr := .node operator (operands.map (·.expr)), type, known }

/-- The type of a result for operands of these types, where both of them are imaginary or one is real and the other one imaginary (C23 G.5.2p1, G.5.3p1); otherwise that of the usual arithmetic conversions. -/
def domainOfResult (operator : Binary) (a b type : Ty) : Ty :=
  match type.correspondingReal with
  | some real =>
    let isProduct := operator = .multiply || operator = .divide
    if a.isImaginary && b.isImaginary then (if isProduct then .floating real else .imaginary real)
    else if isProduct && ((a.isImaginary && !b.isComplex) || (b.isImaginary && !a.isComplex)) then .imaginary real
    else type
  | none => type

/-- An operator on two arithmetic operands after the usual arithmetic conversions. The constraint at the given place is that about decimal floating types. -/
def arithmetic (operator : Binary) (a b : Typed) (clause : String) (paragraph : Nat) : Translate Typed := do
  let (x, y, type) ← usualConversions a b clause paragraph
  let (profile, tags, pragmas) := (← profile, ← tags, (← get).pragmas)
  let result := if operator.isComparison then .int else domainOfResult operator a.type b.type type
  operated (.binary operator type pragmas) [x, y] result fun values => match values with
    | [x, y] => (binaryValue profile tags (direction pragmas type) operator type x y).map (·.1)
    | _ => unsupported clause paragraph

/-- C23 6.5.6 -/
def multiplicative (operator : Binary) (a b : Typed) : Translate Typed := do
  let (a, b) := (← valueOf a, ← valueOf b)
  if !a.type.isArithmetic || !b.type.isArithmetic then refuse "6.5.6" 2
  if operator = .remainder && (!a.type.isInteger || !b.type.isInteger) then refuse "6.5.6" 2
  arithmetic operator a b "6.5.6" 3

/-- A pointer that goes so many elements forward or back. What it points to has to be a complete object type, by the constraint at the given place. -/
def advanced (isBack : Bool) (pointer by_ : Typed) (clause : String) (paragraph : Nat) : Translate Typed := do
  let some element := pointer.type.referenced | refuse clause paragraph
  if !by_.type.isInteger || element.isFunction || !(← isComplete element) then refuse clause paragraph
  let known : Known :=
    if (pointer.known.isAddress || pointer.known.isMoved) && by_.known.isInteger then { isMoved := true }
    else { isExtended := pointer.known.isExtended && by_.known.isConstant }
  return { expr := .node (.advance isBack element) [pointer.expr, by_.expr], type := pointer.type, known }

/-- C23 6.5.7 -/
def additive (operator : Binary) (a b : Typed) : Translate Typed := do
  let (a, b) := (← valueOf a, ← valueOf b)
  if a.type.isArithmetic && b.type.isArithmetic then return ← arithmetic operator a b "6.5.7" 4
  if operator = .add then
    if a.type.isPointer then advanced false a b "6.5.7" 2 else advanced false b a "6.5.7" 2
  else match a.type.referenced, b.type.referenced with
    | some x, some y =>
      if x.isFunction || !(← isComplete x) || !(← isComplete y) || !(← tags).compatibleUnqualified x y then refuse "6.5.7" 3
      return { expr := .node (.distance x) [a.expr, b.expr], type := .integer (← profile).integers.differences }
    | some _, none => advanced true a b "6.5.7" 3
    | _, _ => refuse "6.5.7" 3

/-- C23 6.5.8. Each operand is promoted by itself. -/
def shift (operator : Binary) (a b : Typed) : Translate Typed := do
  let (a, b) := (← valueOf a, ← valueOf b)
  if !a.type.isInteger || !b.type.isInteger then refuse "6.5.8" 2
  let (a, b) := (← promoted a, ← promoted b)
  let (profile, tags) := (← profile, ← tags)
  operated (.binary operator a.type {}) [a, b] a.type fun values => match values with
    | [x, y] => (binaryValue profile tags .toNearest operator a.type x y).map (·.1)
    | _ => unsupported "6.5.8" 3

/-- C23 6.5.9 -/
def relational (operator : Binary) (a b : Typed) : Translate Typed := do
  let (a, b) := (← valueOf a, ← valueOf b)
  if a.type.isReal && b.type.isReal then return ← arithmetic operator a b "6.5.9" 3
  match a.type.referenced, b.type.referenced with
  | some x, some y =>
    if x.isFunction || y.isFunction || !(← tags).compatibleUnqualified x y then refuse "6.5.9" 2
    return { expr := .node (.compare operator) [a.expr, b.expr], type := .int }
  | _, _ => refuse "6.5.9" 2

/-- C23 6.5.10 -/
def equality (operator : Binary) (a b : Typed) : Translate Typed := do
  let (a, b) := (← valueOf a, ← valueOf b)
  if a.type.isArithmetic && b.type.isArithmetic then return ← arithmetic operator a b "6.5.10" 3
  let compared (a b : Typed) : Typed := { expr := .node (.compare operator) [a.expr, b.expr], type := .int }
  match a.type.referenced, b.type.referenced with
  | some x, some y =>
    let isAlike := (← tags).compatibleUnqualified x y || (x.isVoid && y.isObject) || (y.isVoid && x.isObject)
    if !isAlike && !a.isNullConstant && !b.isNullConstant then refuse "6.5.10" 2
    return compared a b
  | some _, none => if b.isNullConstant || b.type.isNullptr then return compared a (← converted a.type b) else refuse "6.5.10" 2
  | none, some _ => if a.isNullConstant || a.type.isNullptr then return compared (← converted b.type a) b else refuse "6.5.10" 2
  | none, none =>
    -- C23 6.5.10p5/5: two of them always compare equal.
    let isNull (own : Typed) : Bool := own.type.isNullptr || own.isNullConstant
    if (a.type.isNullptr || b.type.isNullptr) && isNull a && isNull b then
      return { expr := .comma (.comma (.node .forget [a.expr]) (.node .forget [b.expr])) (.done (.value (truthValue (operator = .equal)))), type := .int }
    refuse "6.5.10" 2

/-- C23 6.5.11, 6.5.12 and 6.5.13 -/
def bitwiseOperator (operator : Binary) (a b : Typed) : Translate Typed := do
  let clause := match operator with
    | .and => "6.5.11"
    | .xor => "6.5.12"
    | _ => "6.5.13"
  let (a, b) := (← valueOf a, ← valueOf b)
  if !a.type.isInteger || !b.type.isInteger then refuse clause 2
  arithmetic operator a b clause 2

/-- What is known of a condition: whether it holds. -/
def holds? (own : Typed) : Translate (Option Bool) := do
  let profile ← profile
  return own.known.value.map (isTrue profile)

/-- C23 6.5.14 and 6.5.15. `isAnd` tells the two apart. The second operand is only evaluated where the first one leaves the result open. -/
def logical (isAnd : Bool) (a b : Typed) : Translate Typed := do
  let clause := if isAnd then "6.5.14" else "6.5.15"
  let (a, b) := (← condition a clause 2, ← condition b clause 2)
  let (one, other) := (← holds? a, ← holds? b)
  let value := match one, other with
    | some one, some other => some (if isAnd then one && other else one || other)
    | some one, none => if one = isAnd then none else some one
    | none, _ => none
  let decided := one = some (!isAnd)
  let accepts := (← profile).translation.acceptsUnevaluated
  -- An operand that isn't evaluated can have what no constant expression has (C23 6.6p3).
  let all (kind : Known → Bool) : Bool := kind a.known && (kind b.known || (decided && accepts))
  let known : Known := { isInteger := all (·.isInteger), isArithmetic := all (·.isArithmetic), isExtended := a.known.isConstant && b.known.isConstant && (a.known.isExtended || b.known.isExtended), value := value.map truthValue }
  let truth : Expr := .branch b.expr (.done (.value (truthValue true))) (.done (.value (truthValue false)))
  let whole : Expr := if isAnd then .branch a.expr truth (.done (.value (truthValue false))) else .branch a.expr (.done (.value (truthValue true))) truth
  if known.isInteger then
    if let some value := known.value then return { expr := .done (.value value), type := .int, known }
  return { expr := whole, type := .int, known }

/-- The type that both pointers of a condition get (C23 6.5.16p7): one to what both refer to, with the qualifiers of both. -/
def commonPointer (x y : Ty) : Translate (Option Ty) := do
  let (profile, tags) := (← profile, ← tags)
  let qualifiers := x.qualifiers.union y.qualifiers
  if tags.compatibleUnqualified x y then return some (.pointer ((compositeOf profile tags x.unqualified y.unqualified).qualify qualifiers))
  if (x.isVoid && y.isObject) || (y.isVoid && x.isObject) then return some (.pointer (Ty.void.qualify qualifiers))
  return none

/-- C23 6.5.16 -/
def conditional (test a b : Typed) : Translate Typed := do
  let test ← condition test "6.5.16" 2
  let (a, b) := (← valueOf a, ← valueOf b)
  let chosen ← holds? test
  let made (a b : Typed) (type : Ty) : Translate Typed := do
    let own := match chosen with
      | some true => a.known
      | some false => b.known
      | none => {}
    let accepts := (← profile).translation.acceptsUnevaluated
    let all (kind : Known → Bool) : Bool := kind test.known && kind own && ((kind a.known && kind b.known) || accepts)
    let known : Known :=
      { isInteger := all (·.isInteger), isArithmetic := all (·.isArithmetic), isAddress := test.known.isInteger && own.isAddress, isMoved := test.known.isInteger && own.isMoved, value := own.value, stop := own.stop
        isExtended := test.known.isConstant && own.isConstant && (test.known.isExtended || own.isExtended) }
    if let (some value, true) := (known.value, known.isConstant) then return { expr := .done (.value value), type, known }
    return { expr := .branch test.expr a.expr b.expr, type, known }
  if a.type.isArithmetic && b.type.isArithmetic then
    let (x, y, type) ← usualConversions a b "6.5.16" 4
    -- Both have the type of the result, also in its domain (C23 6.5.16p6/1).
    made (← converted type x) (← converted type y) type
  else if a.type.isRecord && b.type.isRecord then
    if !(← tags).compatibleUnqualified a.type b.type then refuse "6.5.16" 3
    made a b (compositeOf (← profile) (← tags) a.type b.type)
  else if a.type.isVoid && b.type.isVoid then made a b .void
  else if a.type.isNullptr && b.type.isNullptr then made a b .nullptr
  else match a.type.referenced, b.type.referenced with
    | some x, some y =>
      -- A null pointer constant that is a pointer gives way to the other type (C23 6.5.16p7/2).
      if b.isNullConstant && !a.isNullConstant then return ← made a (← converted a.type b) a.type
      if a.isNullConstant && !b.isNullConstant then return ← made (← converted b.type a) b b.type
      match ← commonPointer x y with
      | some type => made (← converted type a) (← converted type b) type
      | none => refuse "6.5.16" 3
    | some x, none =>
      if !b.isNullConstant && !b.type.isNullptr then refuse "6.5.16" 3
      made a (← unlessModified x b a.type) a.type
    | none, some y =>
      if !a.isNullConstant && !a.type.isNullptr then refuse "6.5.16" 3
      made (← unlessModified y a b.type) b b.type
    | none, none =>
      if (a.type.isNullptr && b.isNullConstant) || (b.type.isNullptr && a.isNullConstant) then
        made (← assigned .nullptr a "6.5.16" 3) (← assigned .nullptr b "6.5.16" 3) .nullptr
      else refuse "6.5.16" 3
where
  /-- A null pointer constant beside a pointer whose type is variably modified: nobody knows that type where its length isn't evaluated (C23 6.5.16p8). -/
  unlessModified (referenced : Ty) (null : Typed) (type : Ty) : Translate Typed := do
    let null ← converted type null
    if referenced.isVariablyModified then return { null with expr := .node (.stop (.undefined ⟨"6.5.16", 8⟩)) [], known := {} } else return null

/-! ## Lvalues -/

/-- What can be changed: no array, nothing with an incomplete type, nothing that is `const`, and no structure or union with such a member (C23 6.3.3.1p1/3). -/
def isModifiable (own : Typed) : Translate Bool := do
  return own.isPlace && !own.type.isArray && (← isComplete own.type) && !hasConst (← tags) deepest own.type
where
  hasConst (tags : Tags) (fuel : Nat) (type : Ty) : Bool :=
    type.qualifiers.isConst || match fuel, type.nonAtomic with
      | fuel + 1, .record number => ((tags.members number).getD []).any fun member => hasConst tags fuel member.type
      | fuel + 1, .array element _ => hasConst tags fuel element
      | _, _ => false

/-- The object or the function that a pointer points to (C23 6.5.4.3p4). -/
def indirection (pointer : Typed) (clause : String) (paragraph : Nat) : Translate Typed := do
  let some type := pointer.type.referenced | refuse clause paragraph
  let isStatic := pointer.known.isAddress || pointer.known.isMoved
  return { expr := .node (.indirect type) [pointer.expr], type, isPlace := !type.isFunction, known := { isStatic } }

/-- C23 6.5.4.3: the address of a function, of what a pointer points to, or of an object that isn't a bit-field and isn't declared with `register`. -/
def addressOf (own : Typed) : Translate Typed := do
  let known : Known := { isAddress := own.known.isStatic || own.type.isFunction }
  let pointer : Ty := .pointer own.type
  match own.expr, own.type with
  | _, .function .. => return { expr := .node (.address own.type) [own.expr], type := pointer, known }
  -- Neither of the two operators is evaluated, and what is left is no lvalue (C23 6.5.4.3p3/3, 6.5.4.3p3/4).
  | .node (.indirect _) [inner], _ =>
    let isMoved := match inner with
      | .node (.advance ..) _ => own.known.isStatic
      | _ => false
    return { expr := inner, type := pointer, known := { isAddress := own.known.isStatic && !isMoved, isMoved } }
  | _, _ =>
    if !own.isPlace || own.bits.isSome || own.isRegister then refuse "6.5.4.3" 1
    touch own
    return { expr := .node (.address own.type) [own.expr], type := pointer, known }

/-- C23 6.5.17.2 -/
def simpleAssignment (place value : Typed) : Translate Typed := do
  if !(← isModifiable place) then refuse "6.5.17.1" 2
  let value ← assigned place.type (← valueOf value) "6.5.17.2" 1
  return { expr := .node (.assign place.type) [place.expr, value.expr], type := place.type.nonAtomic, bits := place.bits }

/-- C23 6.5.17.3, and with it `++` and `--`. `isOld` is whether the result is what was there before. The constraints of the two are at the given place. -/
def compoundAssignment (operator : Binary) (place value : Typed) (isOld : Bool) (clause : String) (paragraph : Nat) : Translate Typed := do
  let value ← valueOf value
  let type := place.type.nonAtomic
  let made (operation : Operation) (value : Typed) : Translate Typed := do
    if !(← isModifiable place) then refuse (if clause = "6.5.17.3" then "6.5.17.1" else clause) (if clause = "6.5.17.3" then 2 else paragraph)
    return { expr := .node (.update place.type operation isOld (← get).pragmas) [place.expr, value.expr], type, bits := place.bits }
  let old : Typed := { expr := .done (.value .nothing), type, bits := place.bits }
  match operator with
  | .add | .subtract =>
    match type.referenced with
    | some element =>
      if !value.type.isInteger || element.isFunction || !(← isComplete element) then refuse clause paragraph
      made (.advance (operator = .subtract) element) value
    | none =>
      if !type.isArithmetic || !value.type.isArithmetic then refuse clause paragraph
      let (_, value, common) ← usualConversions old value "6.5.17.3" 3
      made (.arithmetic operator common) value
  | .multiply | .divide =>
    if !type.isArithmetic || !value.type.isArithmetic then refuse clause 2
    let (_, value, common) ← usualConversions old value "6.5.17.3" 3
    made (.arithmetic operator common) value
  | _ =>
    if !type.isInteger || !value.type.isInteger then refuse clause 2
    if operator.isShift then made (.arithmetic operator (promotedType (← profile) (← tags) type place.bits)) (← promoted value)
    else
      let (_, value, common) ← usualConversions old value "6.5.17.3" 3
      made (.arithmetic operator common) value

/-- C23 6.5.3.5 and 6.5.4.2: 1 is added or subtracted. -/
def increment (isBack isOld : Bool) (place : Typed) : Translate Typed := do
  let (clause, paragraph) := if isOld then ("6.5.3.5", 1) else ("6.5.4.2", 1)
  if !(place.type.isReal || place.type.isPointer) || !(← isModifiable place) then refuse clause paragraph
  compoundAssignment (if isBack then .subtract else .add) place (.integer 1 .int) isOld clause paragraph

/-- A member of a structure or a union by its name (C23 6.5.3.4). It has the qualifiers of what it is in (C23 6.5.3.4p3/3), and it is an lvalue where that is one. Of a value, an array in it needs an object, which lives as long as the full expression
(C23 6.2.4p8). -/
def member (own : Typed) (name : String) (paragraph : Nat) : Translate Typed := do
  let .record number := own.type.nonAtomic | refuse "6.5.3.4" paragraph
  let (profile, tags) := (← profile, ← tags)
  if !(← isComplete own.type) then refuse "6.5.3.4" paragraph
  let some found := findMember profile tags noLengths deepest number name | refuse "6.5.3.4" paragraph
  let type := found.member.type.qualify own.type.qualifiers
  let part : Part := ⟨found.offset, found.member.bits, type⟩
  let isFlexible := match type with
    | .array _ .unknown => true
    | _ => false
  let isConstant := own.known.isRecord || (own.known.value.isSome && own.type.isRecord)
  let value := if !isConstant then none else match own.known.value with
    | some (.bytes bytes) =>
      let size := ((extent? profile tags type).map (·.size)).getD 0
      -- Of a union only the member that has the value can be used in a constant expression (C23 6.6p16).
      match readPart profile tags bytes.toArray part size with
      | .value value => some value
      | .noValue => none
    | _ => none
  let known : Known := { isStatic := own.known.isStatic, value, isInteger := false }
  let isArithmetic := type.isArithmetic && value.isSome
  if own.isPlace || type.isArray then
    let place : Expr := if own.isPlace then own.expr else .node (.keep own.type) [own.expr]
    let padding := paddingBeside profile tags number found
    let expr : Expr := if own.type.isAtomic then .node (.stop (.undefined ⟨"6.5.3.4", 5⟩)) [] else .node (.member part isFlexible padding found.location) [place]
    return { expr, type, isPlace := own.isPlace, bits := found.member.bits, isRegister := own.isRegister, known }
  return { expr := .node (.part part) [own.expr], type := type.nonAtomic, bits := found.member.bits
           known := { known with isInteger := type.isInteger && value.isSome, isArithmetic, isImmediate := isArithmetic, isRecord := type.isRecord && value.isSome } }

/-! ## Calls -/

/-- C23 6.5.3.3. Arguments for the parameters that a function says are converted as if by assignment, and the others are promoted (C23 6.5.3.3p6). -/
def call (function : Typed) (arguments : List Typed) : Translate Typed := do
  let function ← valueOf function
  let some type := function.type.referenced | refuse "6.5.3.3" 1
  let .function result parameters isVariadic _ := type | refuse "6.5.3.3" 1
  if !result.isVoid && (result.isArray || !(← isComplete result)) then refuse "6.5.3.3" 1
  let parameters := parameters.toList
  if arguments.length < parameters.length || (!isVariadic && parameters.length < arguments.length) then refuse "6.5.3.3" 2
  let mut values : List Expr := []
  let mut more : List Ty := []
  for (argument, at_) in arguments.zipIdx do
    let own ← valueOf argument
    -- C23 6.5.3.3p4/1
    if own.type.isVoid then refuse "6.5.3.3" 2
    let own ← match parameters[at_]? with
      | some parameter => assigned parameter.unqualified own "6.5.3.3" 2
      | none => defaultPromoted own
    values := values ++ [own.expr]
    if parameters.length ≤ at_ then more := more ++ [own.type]
  return { expr := .node (.call type more (← get).pragmas) (function.expr :: values), type := result.nonAtomic }
where
  /-- The default argument promotions (C23 6.5.3.3p6/3, 6.5.3.3p6/4). -/
  defaultPromoted (own : Typed) : Translate Typed := do
    if own.type.isInteger then promoted own
    else if own.type = .float then converted .double own
    else return own

/-! ## Names, constants and literals -/

/-- An object or a function is used by an expression that is evaluated, so that it has to be defined somewhere (C23 6.9.1p3/2, 6.9.1p5/2). -/
def use (entity : Entity) (linkage : Linkage) : Translate Unit := do
  if (← get).unevaluated = 0 then
    match entity with
    | .object (.static number) _ => modify fun state => { state with usedObjects := state.usedObjects.insert number }
    | .function number => modify fun state => { state with usedFunctions := state.usedFunctions.insert number }
    | _ => pure ()
  if linkage = .internal then modify fun state => { state with body := state.body.map ({ · with refersToInternal := true }) }

/-- C23 6.5.2p2, 6.5.2p3. A name that isn't declared, or stands for a type, breaks a constraint. -/
def identifier (name : String) : Translate Typed := do
  let found ← match ← lookup name with
    | some own => pure own
    | none =>
      -- `__func__` is declared at the beginning of each function (C23 6.4.3.2p1).
      if name = "__func__" && (← get).body.isSome then
        let body ← body
        let functionName := ((← get).functions[body.number]?.map (·.name)).getD ""
        let bytes := functionName.toList.flatMap (← profile).characters.literal ++ [0]
        let type : Ty := .array (Ty.char.qualify { isConst := true }) (.known bytes.length)
        let number ← newStatic { name, type, initializer := some (.done (.value (.bytes (bytes.map .value)))) }
        let own : Declared := { entity := .object (.static number) none, type }
        -- It has the scope of the function's body.
        let scopes := insertOuter name own (← get).scopes
        modify fun state => { state with scopes }
        pure own
      else refuse "6.5.2" 2
  if !found.isComplete then refuse "6.5.2" 2
  match found.entity with
  | .object own constant =>
    use found.entity found.linkage
    let objects := (← get).objects
    let isStatic := match own with
      | .static number => !((objects[number]?.map (·.isThread)).getD false)
      | .automatic _ => false
    return { expr := .node (.object own found.type) [], type := found.type, isPlace := true, isRegister := found.isRegister, known := { isStatic, value := constant }, object := some own }
  | .function number =>
    use found.entity found.linkage
    return { expr := .node (.function number found.type) [], type := found.type }
  | .enumerator value => return .integer value found.type
  | .typedef | .generic _ => refuse "6.5.2" 2
where
  insertOuter (name : String) (own : Declared) : List Scope → List Scope
    | [] => []
    | scope :: rest => match rest.head?.map fun (next : Scope) => next.kind with
      | some .file | none => { scope with names := scope.names.insert name own } :: rest
      | _ => scope :: insertOuter name own rest

/-- C23 6.5.2p4, 6.4.5 -/
def constant (text : String) : Translate Typed := do
  let profile ← profile
  match text with
  | "true" => return .integer 1 .bool
  | "false" => return .integer 0 .bool
  | "nullptr" => return .constant .nullptr .nullptr { isNull := true }
  | _ =>
    if text.endsWith "'" then
      let (value, type) ← exactly (characterConstant profile text)
      return .integer value (.integer type)
    let isFloating := (integerConstant? profile text).isNone
    if isFloating then
      let pragmas := (← get).pragmas
      let isDecimal := ((partsOfFloating text).bind fun (_, _, _, _, suffix) => floatingSuffix profile suffix).any (·.isDecimal)
      let (value, type) ← exactly (floatingConstant profile (direction pragmas (.floating (if isDecimal then .decimal64 else .double))) text)
      return .constant (.floating value) (.floating type) { isArithmetic := true, isImmediate := true }
    let (value, type) ← exactly (integerConstant profile text)
    return .integer value (.integer type)

/-- C23 6.5.2p5, 6.4.6p6: an array with static storage duration, for each literal a new one. -/
def literal (texts : List String) : Translate Typed := do
  let profile ← profile
  let (units, type, _) ← exactly (stringLiteral profile texts)
  let whole : Ty := .array (.integer type) (.known units.length)
  let number ← newStatic { name := "", type := whole, isLiteral := true, initializer := some (.done (.value (.bytes (bytesOfUnits profile type units)))) }
  return { expr := .node (.object (.static number) whole) [], type := whole, isPlace := true, known := { isStatic := true } }

/-! ## Sizes -/

/-- The size of a type, or what computes it where it has a variable length (C23 6.5.4.5p2). -/
def sizeOfType (type : Ty) (isEvaluated : Expr → Expr) : Translate Typed := do
  let size : Ty := .integer (← profile).integers.sizes
  if type.isFunction || type.isVoid || !(← isComplete type) then refuse "6.5.4.5" 1
  if type.isVariableLength then return { expr := isEvaluated (.node (.sizeOf type) []), type := size }
  return .integer (← extent type).size size

/-- Lengths that change nothing of a result: nobody knows whether they are evaluated (C23 6.7.7.3p5/3). -/
def perhaps (sizes : List (Nat × Expr)) (own : Typed) : Typed :=
  match lengthsOf sizes with
  | some lengths => { own with expr := .branch (.node (.choose "6.7.7.3" 5) []) (.comma lengths own.expr) own.expr, known := {} }
  | none => own

/-- C23 6.5.5 -/
def cast (type : Ty) (sizes : List (Nat × Expr)) (own : Typed) : Translate Typed := do
  let own ← match type.nonAtomic with
    | .void => return { expr := behindSizes sizes (.node .forget [← discarded own]), type := .void }
    | _ => valueOf own
  let to := type.nonAtomic
  if !to.isScalar || !own.type.isScalar then refuse "6.5.5" 2
  let from_ := own.type
  if (to.isPointer && from_.isFloating) || (to.isFloating && from_.isPointer) then refuse "6.5.5" 4
  if from_.isNullptr && !(to.isPointer || to = .bool || to.isNullptr) then refuse "6.5.5" 4
  if to.isNullptr && !(own.isNullConstant || from_.isNullptr) then refuse "6.5.5" 4
  let result ← if to.isNullptr then assigned .nullptr own "6.5.5" 4 else converted to own (isCast := true)
  return if sizes.isEmpty then result else { result with expr := behindSizes sizes result.expr, known := {} }

end Translate

end IsoC
