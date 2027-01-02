import IsoC.Translate.Parts

/-!
# Expressions

C23 6.5: what each operator asks of its operands, which conversions it makes, and what it is in the core. A constraint that is broken stops with its paragraph.
-/

namespace IsoC

open Grammar (Rule)


namespace Translate

/-! ## Operators -/

/-- What an operator gives for operands that are known at translation time, and what kind of constant expression that is: an integer or an arithmetic one where all operands are (C23 6.6p5/2, 6.6p17). -/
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

/-- An operator with its operands. What is known already is computed here, unless the program could see that it isn't done when it is evaluated (C23 6.6p2). -/
def operated (operator : Operator) (operands : List Typed) (type : Ty) (compute : List Value → Except Stop Value) : Translate Typed := do
  let known := folded operands type compute
  let isLate := (← get).pragmas.isLate (← profile).floating.accuracy (type :: operands.map (·.type))
  match known.value with
  | some value => if !isLate then return { expr := .done (.value value), type, known }
  | none => pure ()
  return { expr := .node operator (operands.map (·.expr)), type, known }

/-- The type of a result for operands of these types, where both of them are imaginary or one is real and the other one imaginary (C23 G.5.2p1/1 to G.5.2p1/3, G.5.3p1/1, G.5.3p1/2, G.5.1p1); otherwise that of the usual arithmetic
conversions. -/
def domainOfResult (operator : Binary) (a b type : Ty) : Ty :=
  match type.correspondingReal with
  | some real =>
    let isProduct := operator = .multiply || operator = .divide
    if a.isImaginary && b.isImaginary then (if isProduct then .floating real else .imaginary real)
    else if isProduct && ((a.isImaginary && !b.isComplex) || (b.isImaginary && !a.isComplex)) then .imaginary real
    else type
  | none => type

/-- An operator on two arithmetic operands after the usual arithmetic conversions. The constraint at the given place is that about decimal floating types (C23 F.7p1, F.7p2). -/
def arithmetic (operator : Binary) (a b : Typed) (clause : String) (paragraph : Nat) : Translate Typed := do
  let (x, y, type) ← usualConversions a b clause paragraph
  let (profile, tags, pragmas) := (← profile, ← tags, (← get).pragmas)
  let result := if operator.isComparison then .int else domainOfResult operator a.type b.type type
  -- C23 5.3.5.3.3p26/1: both operands and the result are in this type's format.
  let held := type.evaluated profile
  if let some fused := fusedOf profile pragmas operator held x y then
    return { expr := fused, type := result, known := folded [x, y] result fun _ => unsupported "6.5.1" 8, wider := if held = type then none else some (result.evaluated profile) }
  let own ← operated (.binary operator held pragmas) [x, y] result fun values => match values with
    | [x, y] => (binaryValue profile tags (direction profile pragmas type) operator held x y).map (·.1)
    | _ => unsupported clause paragraph
  return if held = type || operator.isComparison then own else { own with wider := some (result.evaluated profile) }
where
  /-- A product that is a summand, and not in parentheses only: with the sum it is one operation, rounded once, where an implementation does that and nobody forbids it (C23 6.5.1p8). -/
  fusedOf (profile : Profile) (pragmas : Pragmas) (operator : Binary) (held : Ty) (x y : Typed) : Option Expr :=
    if !profile.floating.contracts || !pragmas.contracts || !(operator = .add || operator = .subtract) then none
    else match held, x.expr, y.expr with
      | .floating _, .node (.binary .multiply type _) [a, b], c => if type = held then some (.node (.fused held false (operator = .subtract) pragmas) [a, b, c]) else none
      | .floating _, c, .node (.binary .multiply type _) [a, b] => if type = held then some (.node (.fused held (operator = .subtract) false pragmas) [a, b, c]) else none
      | _, _, _ => none

/-- C23 6.5.6, 6.5.6p2/1, 6.5.6p2/2, 6.5.6p4, 6.5.6p3 -/
def multiplicative (operator : Binary) (a b : Typed) : Translate Typed := do
  let (a, b) := (← valueOf a, ← valueOf b)
  if !a.type.isArithmetic || !b.type.isArithmetic then refuse "6.5.6" 2
  if operator = .remainder && (!a.type.isInteger || !b.type.isInteger) then refuse "6.5.6" 2
  arithmetic operator a b "6.5.6" 3

/-- A pointer that goes so many elements forward or back. What it points to has to be a complete object type, by the constraint at the given place (C23 6.5.7p9/1). -/
def advanced (isBack : Bool) (pointer by_ : Typed) (clause : String) (paragraph : Nat) : Translate Typed := do
  let some element := pointer.type.referenced | refuse clause paragraph
  if !by_.type.isInteger || element.isFunction || !(← isComplete element) then refuse clause paragraph
  let known : Known :=
    if (pointer.known.isAddress || pointer.known.isMoved) && by_.known.isInteger then { isMoved := true }
    else { isExtended := pointer.known.isExtended && by_.known.isConstant }
  return { expr := .node (.advance isBack element) [pointer.expr, by_.expr], type := pointer.type, known }

/-- C23 6.5.7, 6.5.7p2/1, 6.5.7p2/2, 6.5.7p3/1 to 6.5.7p3/5, 6.5.7p5, 6.5.7p10/2, 6.5.7p4 -/
def additive (operator : Binary) (a b : Typed) : Translate Typed := do
  let (a, b) := (← valueOf a, ← valueOf b)
  if a.type.isArithmetic && b.type.isArithmetic then return ← arithmetic operator a b "6.5.7" 4
  if operator = .add then
    if a.type.isPointer then advanced false a b "6.5.7" 2 else advanced false b a "6.5.7" 2
  else match a.type.referenced, b.type.referenced with
    | some x, some y =>
      if x.isFunction || !(← isComplete x) || !(← isComplete y) || !(← tags).compatibleUnqualified x y then refuse "6.5.7" 3
      return withLengths x y { expr := .node (.distance x) [a.expr, b.expr], type := .integer (← profile).integers.differences }
    | some _, none => advanced true a b "6.5.7" 3
    | _, _ => refuse "6.5.7" 3

/-- C23 6.5.8. Each operand is promoted by itself (C23 6.5.8p3/1, 6.5.8p2). -/
def shift (operator : Binary) (a b : Typed) : Translate Typed := do
  let (a, b) := (← valueOf a, ← valueOf b)
  if !a.type.isInteger || !b.type.isInteger then refuse "6.5.8" 2
  let (a, b) := (← promoted a, ← promoted b)
  let (profile, tags) := (← profile, ← tags)
  operated (.binary operator a.type {}) [a, b] a.type fun values => match values with
    | [x, y] => (binaryValue profile tags .toNearest operator a.type x y).map (·.1)
    | _ => unsupported "6.5.8" 3

/-- C23 6.5.9, 6.5.9p2/1 to 6.5.9p2/3, 6.5.9p4/1, 6.5.9p7/2, 6.5.9p3 -/
def relational (operator : Binary) (a b : Typed) : Translate Typed := do
  let (a, b) := (← valueOf a, ← valueOf b)
  if a.type.isReal && b.type.isReal then return ← arithmetic operator a b "6.5.9" 3
  match a.type.referenced, b.type.referenced with
  | some x, some y =>
    if x.isFunction || y.isFunction || !(← tags).compatibleUnqualified x y then refuse "6.5.9" 2
    return withLengths x y { expr := .node (.compare operator) [a.expr, b.expr], type := .int }
  | _, _ => refuse "6.5.9" 2

/-- C23 6.5.10, 6.5.10p2/1 to 6.5.10p2/7, 6.5.10p4/3, 6.5.10p5/1, 6.5.10p6/1 to 6.5.10p6/3, 6.5.10p3 -/
def equality (operator : Binary) (a b : Typed) : Translate Typed := do
  let (a, b) := (← valueOf a, ← valueOf b)
  if a.type.isArithmetic && b.type.isArithmetic then return ← arithmetic operator a b "6.5.10" 3
  let compared (a b : Typed) : Typed := { expr := .node (.compare operator) [a.expr, b.expr], type := .int }
  match a.type.referenced, b.type.referenced with
  | some x, some y =>
    let isAlike := (← tags).compatibleUnqualified x y || (x.isVoid && y.isObject) || (y.isVoid && x.isObject)
    if !isAlike && !a.isNullConstant && !b.isNullConstant then refuse "6.5.10" 2
    return if a.isNullConstant || b.isNullConstant then compared a b else withLengths x y (compared a b)
  | some _, none => if b.isNullConstant || b.type.isNullptr then return compared a (← converted a.type b) else refuse "6.5.10" 2
  | none, some _ => if a.isNullConstant || a.type.isNullptr then return compared (← converted b.type a) b else refuse "6.5.10" 2
  | none, none =>
    -- C23 6.5.10p5/5: two of them always compare equal.
    let isNull (own : Typed) : Bool := own.type.isNullptr || own.isNullConstant
    if (a.type.isNullptr || b.type.isNullptr) && isNull a && isNull b then
      return { expr := .comma (.comma (.node .forget [a.expr]) (.node .forget [b.expr])) (.done (.value (truthValue (operator = .equal)))), type := .int }
    refuse "6.5.10" 2

/-- C23 6.5.11, 6.5.12 and 6.5.13, 6.5.1p4/1, 6.5.11p2, 6.5.11p3, 6.5.12p2, 6.5.12p3, 6.5.13p2, 6.5.13p3 -/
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

/-- `&&` and `||`; `isAnd` tells the two apart. The second operand is only evaluated where the first one leaves the result open, and behind a sequence point (C23 6.5.14p4/1, 6.5.14p4/2, 6.5.15p4/1, 6.5.15p4/2). There is none behind the
second one, so that what it changes is unsequenced with what stands around all of it (C23 6.5.14p2, 6.5.14p3/2, 6.5.15p2, 6.5.15p3/2). -/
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
  let truth : Expr := .node (.truth false) [b.expr]
  let whole : Expr := if isAnd then .branch a.expr truth (.done (.value (truthValue false))) else .branch a.expr (.done (.value (truthValue true))) truth
  if known.isInteger then
    if let some value := known.value then return { expr := .done (.value value), type := .int, known }
  return { expr := whole, type := .int, known }

/-- The type that both pointers of a condition get (C23 6.5.16p7/1): one to what both refer to, with the qualifiers of both. -/
def commonPointer (x y : Ty) : Translate (Option Ty) := do
  let (profile, tags) := (← profile, ← tags)
  let qualifiers := x.qualifiers.union y.qualifiers
  if tags.compatibleUnqualified x y then return some (.pointer ((compositeOf profile tags x.unqualified y.unqualified).qualify qualifiers))
  if (x.isVoid && y.isObject) || (y.isVoid && x.isObject) then return some (.pointer (Ty.void.qualify qualifiers))
  return none

/-- C23 6.5.16, 6.5.16p3/1 to 6.5.16p3/8, 6.5.16p5/2, 6.5.16p6/2, 6.5.16p6/3, 6.5.16p2, 6.5.16p4 -/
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
      | some type =>
        -- The composite type needs a length that only the other operand computes (C23 6.2.7p3/7).
        let (left, right) := (← converted type a, ← converted type b)
        let without (own other : Typed) : Typed := if needs deepest x y (lengthsIn other.expr) then stopped own "6.2.7" 3 else own
        return withLengths x y (← made (without left b) (without right a) type)
      | none => refuse "6.5.16" 3
    | some x, none =>
      if !b.isNullConstant && !b.type.isNullptr then refuse "6.5.16" 3
      made a (unlessModified x a (← converted a.type b)) a.type
    | none, some y =>
      if !a.isNullConstant && !a.type.isNullptr then refuse "6.5.16" 3
      made (unlessModified y b (← converted b.type a)) b b.type
    | none, none =>
      if (a.type.isNullptr && b.isNullConstant) || (b.type.isNullptr && a.isNullConstant) then
        made (← assigned .nullptr a "6.5.16" 3) (← assigned .nullptr b "6.5.16" 3) .nullptr
      else refuse "6.5.16" 3
where
  stopped (own : Typed) (clause : String) (paragraph : Nat) : Typed := { own with expr := .node (.stop (.undefined ⟨clause, paragraph⟩)) [], known := {} }
  /-- Whether two arrays, or what two types are derived from, have a length that is one of these where neither has one that is known. -/
  needs (fuel : Nat) (a b : Ty) (lengths : List Nat) : Bool :=
    match fuel, a.unqualified, b.unqualified with
    | fuel + 1, .array x n, .array y m =>
      let isOpen := match n, m with
        | .known _, _ | _, .known _ => false
        | n, m => [n, m].any fun own => match own with | .computed number => lengths.contains number | _ => false
      isOpen || needs fuel x y lengths
    | fuel + 1, .pointer x, .pointer y | fuel + 1, .atomic x, .atomic y | fuel + 1, .function x .., .function y .. => needs fuel x y lengths
    | _, _, _ => false
  /-- A null pointer constant beside a pointer whose type has a length that only the pointer's own expression computes (C23 6.5.16p8). -/
  unlessModified (referenced : Ty) (pointer null : Typed) : Typed :=
    if needs deepest referenced referenced (lengthsIn pointer.expr) then stopped null "6.5.16" 8 else null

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

/-- The object or the function that a pointer points to (C23 6.5.4.3p4/1 to 6.5.4.3p4/3). -/
def indirection (pointer : Typed) (clause : String) (paragraph : Nat) : Translate Typed := do
  let some type := pointer.type.referenced | refuse clause paragraph
  let isStatic := pointer.known.isAddress || pointer.known.isMoved
  return { expr := .node (.indirect type) [pointer.expr], type, isPlace := !type.isFunction, known := { isStatic } }

/-- C23 6.5.4.3: the address of a function, of what a pointer points to, or of an object that isn't a bit-field and isn't declared with `register` (C23 6.5.4.3p3/1, 6.5.4.3p3/2, 6.5.4.3p1). -/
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

/-- C23 6.5.17.2, 6.5.17.1p3/3, 6.5.17.1p2 -/
def simpleAssignment (place value : Typed) : Translate Typed := do
  if !(← isModifiable place) then refuse "6.5.17.1" 2
  let source := value.type
  let value ← assigned place.type (← valueOf value) "6.5.17.2" 1
  -- C23 6.5.17.2p3: only a value that is that of an object, and goes into another one as it is, can come from one that overlaps.
  let source := match value.expr with
    | .node (.load _) _ | .node (.convert ..) [.node (.load _) _] => some source
    | _ => none
  return { expr := .node (.assign place.type source) [place.expr, value.expr], type := place.type.nonAtomic, bits := place.bits }

/-- C23 6.5.17.3, and with it `++` and `--`. `isOld` is whether the result is what was there before. The constraints of the two are at the given place (C23 6.5.17.3p1, 6.5.17.3p2, 6.5.17.3p3). -/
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

/-- C23 6.5.3.5 and 6.5.4.2, 6.5.3.5p2/3, 6.5.3.5p3, 6.5.4.2p2/1 to 6.5.4.2p2/4, 6.5.4.2p3, 6.5.3.5p1, 6.5.4.2p1: 1 is added or subtracted. -/
def increment (isBack isOld : Bool) (place : Typed) : Translate Typed := do
  let (clause, paragraph) := if isOld then ("6.5.3.5", 1) else ("6.5.4.2", 1)
  if !(place.type.isReal || place.type.isPointer) || !(← isModifiable place) then refuse clause paragraph
  compoundAssignment (if isBack then .subtract else .add) place (.integer 1 .int) isOld clause paragraph

/-- A member of a structure or a union by its name (C23 6.5.3.4). It has the qualifiers of what it is in (C23 6.5.3.4p3/3), and it is an lvalue where that is one. Of a value, an array in it needs an object, which lives as long as the full
expression (C23 6.2.4p8, 6.5.3.4p1, 6.5.3.4p3/1, 6.6p6/1, 6.6p7/5, 6.6p15, 6.7.2p14). -/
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
    let expr : Expr := if own.type.isAtomic || found.isInAtomic then .node (.stop (.undefined ⟨"6.5.3.4", 5⟩)) [] else .node (.member part isFlexible padding found.location) [place]
    return { expr, type, isPlace := own.isPlace, bits := found.member.bits, isRegister := own.isRegister, known }
  return { expr := .node (.part part) [own.expr], type := type.nonAtomic, bits := found.member.bits
           known := { known with isInteger := type.isInteger && value.isSome, isArithmetic, isImmediate := isArithmetic, isRecord := type.isRecord && value.isSome } }

/-! ## Calls -/

/-- C23 6.5.3.3. `isByName` is whether the program calls a function by its name, without parentheses around that, as it has to for a macro: only then a pragma for a constant direction of rounding can count for it (C23 7.6.3p4/2, 7.6.3p4/3).
Arguments for the parameters that a function says are converted as if by assignment, and the others are promoted (C23 6.5.3.3p6/1, 6.5.3.3p6/2, 6.5.3.3p6/5, 6.5.3.3p2/1, 6.5.3.3p2/2, 6.5.3.3p5/1, 6.5.3.3p5/2, 6.9.2p11/2, F.3p12/1, F.3p12/2,
6.5.3.3p1). -/
def call (function : Typed) (arguments : List Typed) (isByName : Bool := true) : Translate Typed := do
  let pragmas := (← get).pragmas
  let isConstant := pragmas.rounding.isSome || pragmas.decimalRounding.isSome
  let isRounded ← match function.expr with
    | .node (.function number _) _ =>
      let own := (← get).functions[number]?
      if isConstant && isByName && own.any fun own => own.body.isNone && Headers.isRoundedByPragma own.name then
        -- Since the last header no `#undef` has taken the macro away.
        let here := (← get).here
        let said := ((← read).tokens.extract 0 (here + 1)).toList.flatMap (·.pragmas) |>.filter fun (kind, what) => kind = "#include" || (kind = "#undef" && own.any (·.name = what))
        pure (said.getLast?.all (·.1 = "#include"))
      else pure false
    | _ => pure false
  let pragmas := if isRounded then pragmas else { pragmas with rounding := none, decimalRounding := none }
  let function ← valueOf function
  let some type := function.type.referenced | refuse "6.5.3.3" 1
  let .function result parameters isVariadic _ := type | refuse "6.5.3.3" 1
  if !result.isVoid && (result.isArray || !(← isComplete result)) then refuse "6.5.3.3" 1
  let parameters := parameters.toList
  if arguments.length < parameters.length || (!isVariadic && parameters.length < arguments.length) then refuse "6.5.3.3" 2
  let mut values : List Expr := []
  let mut more : List Ty := []
  let mut passed : List (Option Ty) := []
  for (argument, at_) in arguments.zipIdx do
    let own ← valueOf argument
    -- C23 6.5.3.3p4/1: one without a value, for which no parameter says a type.
    if own.type.isVoid then (if at_ < parameters.length then refuse "6.5.3.3" 2 else undefined "6.3.3.2" 1)
    let own ← match parameters[at_]? with
      | some parameter => assigned parameter.unqualified own "6.5.3.3" 2
      | none => defaultPromoted own
    values := values ++ [own.expr]
    if parameters.length ≤ at_ then more := more ++ [own.type]
    else
      let source := (← valueOf argument).type
      passed := passed ++ [if (parameters[at_]?).any (·.isVariablyModified) && !argument.isNullConstant then some source else none]
  return { expr := .node (.call type more pragmas (if passed.any (·.isSome) then passed else [])) (function.expr :: values), type := result.nonAtomic }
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

/-- C23 6.5.2p2, 6.5.2p3. A name that isn't declared, or stands for a type, breaks a constraint (C23 6.4.3.2p1/2, 6.4.3.2p1/3, 6.4.3.2p2, 6.4.5.4p3, 6.6p7/1 to 6.6p7/4, 6.6p7/6). -/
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
      -- The macro was suppressed, by parentheses or by `#undef`, and no declaration has the name.
      else match Headers.macroOnly name with
        | some place => throw (.undefined place)
        | none => refuse "6.5.2" 2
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

/-- C23 6.5.2p4/1, 6.5.2p4/2, 6.4.5, 6.4.5.6p3, 6.4.5.6p4/1 -/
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
    let isFloating := (integerConstant? profile text).isNone && (extendedSuffix? profile text).isNone
    if isFloating then
      let pragmas := (← get).pragmas
      let isDecimal := ((partsOfFloating text).bind fun (_, _, _, _, suffix) => floatingSuffix profile suffix).any (·.isDecimal)
      let (value, type) ← exactly (floatingConstant profile (direction profile pragmas (.floating (if isDecimal then .decimal64 else .double))) text)
      let evaluated := type.evaluated profile
      return { Typed.constant (.floating value) (.floating type) { isArithmetic := true, isImmediate := true } with wider := if evaluated = type then none else some (.floating evaluated) }
    let (value, type) ← exactly (integerConstant profile text)
    return .integer value (.integer type)

/-- C23 6.5.2p5/1, 6.5.2p5/2, 6.4.6p6/2: an array with static storage duration, for each literal a new one. -/
def literal (texts : List String) : Translate Typed := do
  let profile ← profile
  let (units, type, _) ← exactly (stringLiteral profile texts)
  let whole : Ty := .array (.integer type) (.known units.length)
  let number ← newStatic { name := "", type := whole, isLiteral := true, canShare := true, initializer := some (.done (.value (.bytes (bytesOfUnits profile type units)))) }
  return { expr := .node (.object (.static number) whole) [], type := whole, isPlace := true, known := { isStatic := true } }

/-! ## Sizes -/

/-- The size of a type, or what computes it where it has a variable length (C23 6.5.4.5p2/1 to 6.5.4.5p2/3). -/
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

/-- C23 6.5.5, 6.5.5p4/1 to 6.5.5p4/4, 6.5.5p5, 6.5.5p6/1 to 6.5.5p6/3, 6.5.5p2 -/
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
