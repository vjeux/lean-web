import IsoC.Translate.Names

/-!
# Expressions with their types

What an expression is besides what it does: its type, whether it is an lvalue, and what is known of it at translation time (C23 6.6). Here are the conversions that happen without being asked for (C23 6.3), and what an assignment can convert
(C23 6.5.17.2p1).
-/

namespace IsoC

/-- What kind of constant expression something is (C23 6.6). None of these holds for an expression that isn't constant. -/
structure Known where
  /-- An integer constant expression (C23 6.6p8). -/
  isInteger : Bool := false
  /-- An arithmetic constant expression (C23 6.6p10). -/
  isArithmetic : Bool := false
  /-- A floating constant, or a named constant or the constant of a compound literal with arithmetic type: as the operand of a cast it can be in an integer constant expression (C23 6.6p8/1). -/
  isImmediate : Bool := false
  /-- An address constant (C23 6.6p11). -/
  isAddress : Bool := false
  /-- An address constant with an integer constant expression added or subtracted (C23 6.6p9/8). -/
  isMoved : Bool := false
  /-- An lvalue of which the address is an address constant: an object with static storage duration, and what is reached from it without looking at a value (C23 6.6p11, 6.6p12). -/
  isStatic : Bool := false
  /-- A structure or union constant (C23 6.6p13). -/
  isRecord : Bool := false
  /-- `nullptr`, or an integer constant expression that is 0 cast to `void *` (C23 6.3.3.3p3). -/
  isNull : Bool := false
  /-- Another form that an implementation accepts (C23 6.6p14). -/
  isExtended : Bool := false
  /-- Its value, where it is known. -/
  value : Option Value := none
  /-- Why it has no value, although its form is that of a constant expression. -/
  stop : Option Stop := none
deriving Repr, Inhabited

/-- Whether it is one of the constant expressions that an initializer can be (C23 6.6p9). -/
def Known.isConstant (own : Known) : Bool :=
  own.isInteger || own.isArithmetic || own.isAddress || own.isMoved || own.isRecord || own.isNull || own.isExtended

structure Typed where
  expr : Expr
  type : Ty
  /-- Whether it is an lvalue (C23 6.3.3.1p1/1). -/
  isPlace : Bool := false
  /-- The width, where it designates a bit-field. -/
  bits : Option Nat := none
  /-- Whether it designates something of an object that is declared with `register`. -/
  isRegister : Bool := false
  known : Known := {}
  /-- The object that it designates all of, where it is an identifier. -/
  object : Option ObjectId := none
  /-- Where an initializer has been converted: its type and what was known of it before that, which an object with `constexpr` asks for (C23 6.7.2p5/4, 6.7.2p6). -/
  given : Option (Ty × Known) := none
deriving Repr, Inhabited

/-- A value that is known, as an expression. -/
def Typed.constant (value : Value) (type : Ty) (known : Known) : Typed :=
  { expr := .done (.value value), type, known := { known with value := some value } }

/-- An integer constant expression with this value. -/
def Typed.integer (n : Int) (type : Ty) : Typed :=
  .constant (.integer n) type { isInteger := true, isArithmetic := true }

/-- A null pointer constant: an integer constant expression that is 0, one cast to `void *`, or `nullptr` (C23 6.3.3.3p3). -/
def Typed.isNullConstant (own : Typed) : Bool :=
  own.known.isNull || (own.known.isInteger && own.known.value = some (.integer 0))

namespace Translate

/-- The direction of rounding for what is computed at translation time (C23 7.6.3p4/4, F.8.4p1). -/
def direction (pragmas : Pragmas) (type : Ty) : Floating.Direction :=
  ((if (type.correspondingReal.map (·.isDecimal)).getD false then pragmas.decimalRounding else pragmas.rounding)).getD .toNearest

/-! ## Values of objects -/

/-- The object of this function whose address is taken, so that it couldn't have been declared with `register` (C23 6.3.3.1p2/4). -/
def touch (own : Typed) : Translate Unit :=
  match own.object with
  | some (.automatic number) => modifyBody fun body => { body with objects := body.objects.modify number ({ · with isUntouched := false }) }
  | _ => pure ()

/-- What an lvalue, an array or a function becomes where it is used as a value (C23 6.3.3.1): an lvalue the value that the object has, without its qualifiers and the `_Atomic` of its type, an array a pointer to its first element, and a
function a pointer to itself. -/
def valueOf (own : Typed) : Translate Typed := do
  let profile ← profile
  match own.type with
  | .array element _ =>
    -- C23 6.3.3.1p3/2
    if own.isRegister then undefined "6.3.3.1" 3
    touch own
    return { expr := .node (.decay element) [own.expr], type := .pointer element, known := { isAddress := own.known.isStatic } }
  | .function .. =>
    return { expr := .node (.address own.type) [own.expr], type := .pointer own.type, known := { isAddress := true } }
  | type =>
    if !own.isPlace then return { own with type := type.nonAtomic }
    if type.isVoid then return { expr := .node .forget [own.expr], type := .void }
    -- C23 6.3.3.1p2/3
    if !(← isComplete type) then undefined "6.3.3.1" 2
    match own.known.value with
    | some value =>
      -- A named constant, or the constant of a compound literal, has its value already, also where no object has one yet: in the initializer of another one (C23 6.7.2p16).
      let isArithmetic := type.isArithmetic
      return { expr := .done (.value value), type := type.nonAtomic, bits := own.bits
               known := { value := some value, isInteger := type.isInteger, isArithmetic, isImmediate := isArithmetic, isRecord := type.isRecord, isNull := type.isNullptr
                          isAddress := type.isPointer && value = nullPointer profile } }
    | none => return { expr := .node (.load type) [own.expr], type := type.nonAtomic, bits := own.bits }

/-! ## Conversions -/

/-- What is known of a converted expression. `isCast` is whether the program asks for it. -/
def convertedKnown (from_ to : Ty) (known : Known) (isCast : Bool) : Translate Known := do
  let (profile, tags) := (← profile, ← tags)
  let pragmas := (← get).pragmas
  if to.isArithmetic && from_.isArithmetic then
    let result := known.value.map fun value => convertArithmetic profile tags (direction pragmas (if to.isFloating then to else from_)) from_ to value
    let (value, stop) := match result with
      | some (.ok (some value, _)) => (some value, known.stop)
      | some (.ok (none, _)) => (none, some (.undefined ⟨"6.3.2.4", 1⟩))
      | some (.error why) => (none, some why)
      | none => (none, known.stop)
    return { value, stop
             isInteger := to.isInteger && (known.isInteger || (isCast && known.isImmediate && from_.isArithmetic))
             isArithmetic := known.isArithmetic
             isExtended := known.isExtended }
  else if to.isPointer then
    let isNull := known.isNull || (known.isInteger && known.value = some (.integer 0))
    let value := if isNull || known.value = some (nullPointer profile) then some (nullPointer profile) else none
    return { value
             isAddress := known.isAddress || isNull || (isCast && known.isInteger)
             isMoved := known.isMoved
             isExtended := known.isExtended
             -- C23 6.3.3.3p3: only an integer constant expression, cast to a pointer to `void` without qualifiers.
             isNull := isCast && isNull && to = .pointer .void && from_.isInteger }
  else if to.isInteger && to.unqualified = .bool then
    -- An address is none of an object where it is null (C23 6.3.2.2p1).
    let value := known.value.map fun own => truthValue (isTrue profile own)
    return { value, isExtended := profile.translation.hasExtendedConstants && known.isConstant }
  else return { isExtended := profile.translation.hasExtendedConstants && known.isConstant }

/-- An expression converted to another type. One that has the type already stays as it is, unless its value can have more range or precision than its type (C23 6.3.1p1/3, 6.5.5p7). -/
def converted (to : Ty) (own : Typed) (isCast : Bool := false) : Translate Typed := do
  let to := to.nonAtomic
  if own.type = to && !isCast then return own
  let evaluation := (← profile).floating.evaluation
  let known ← convertedKnown own.type to own.known isCast
  if own.type = to && (!to.isFloating || evaluation = 0) then return { own with known := if isCast then known else own.known, isPlace := false, object := none, bits := none }
  match known.value with
  -- What is known stays known, as long as nothing has to happen for it.
  | some value => return { expr := .done (.value value), type := to, known }
  | none => return { expr := .node (.convert own.type to (← get).pragmas) [own.expr], type := to, known }

/-- An operand after the integer promotions (C23 6.3.2.1p2). -/
def promoted (own : Typed) : Translate Typed := do
  let type := promotedType (← profile) (← tags) own.type own.bits
  converted type { own with bits := none }

/-- The usual arithmetic conversions of two operands with arithmetic type (C23 6.3.2.8p1). They break the constraint of their operator where one of them is decimal and the other one is standard, complex or imaginary. With
imaginary operands the types are those of Annex G, and each operator has its own rules (C23 G.5). -/
def usualConversions (a b : Typed) (clause : String) (paragraph : Nat) : Translate (Typed × Typed × Ty) := do
  let (a, b) := (← promoted a, ← promoted b)
  match ← exactly (usual (← profile) (← tags) a.type b.type) with
  | some (left, right, type) => return (← converted left a, ← converted right b, type)
  | none => refuse clause paragraph

/-! ## As if by assignment -/

/-- Whether pointers to these types can be assigned to one another, the first one from the second one (C23 6.5.17.2p1/4, 6.5.17.2p1/5): they are compatible but for their qualifiers, or one of them is `void` and the other one is an
object type, and the first one has all qualifiers of the second one. -/
def pointsAlike (to from_ : Ty) : Translate Bool := do
  let isLikely := (← tags).compatibleUnqualified to from_ || (to.isVoid && from_.isObject) || (from_.isVoid && to.isObject)
  return isLikely && to.qualifiers.hasAll from_.qualifiers

/-- A value as an object of a type has it after an assignment (C23 6.5.17.2p2). Where no rule of C23 6.5.17.2p1 allows it, the constraint at the given place is broken. -/
def assigned (to : Ty) (own : Typed) (clause : String) (paragraph : Nat) : Translate Typed := do
  let to := to.nonAtomic
  let from_ := own.type.nonAtomic
  if to.isArithmetic && from_.isArithmetic then converted to own
  else if to.isRecord then
    if (← tags).compatibleUnqualified to from_ then return { own with type := to } else refuse clause paragraph
  else match to.referenced, from_.referenced with
    | some x, some y =>
      if (← pointsAlike x y) || own.isNullConstant then converted to own else refuse clause paragraph
    | some _, none => if own.isNullConstant || from_.isNullptr then converted to own else refuse clause paragraph
    | none, _ =>
      if to.isNullptr && (own.isNullConstant || from_.isNullptr) then return { own with expr := .comma (.node .forget [own.expr]) (.done (.value .nullptr)), type := .nullptr, known := { isNull := own.known.isConstant || own.isNullConstant, value := some .nullptr } }
      else if to = .bool && (from_.isPointer || from_.isNullptr) then converted to own
      else refuse clause paragraph

/-- An expression as a condition is evaluated: whether it compares unequal to 0 (C23 6.5.4.4p5, 6.8.5.2p2). It has to have scalar type, by the constraint at the given place. -/
def condition (own : Typed) (clause : String) (paragraph : Nat) : Translate Typed := do
  let own ← valueOf own
  if !own.type.isScalar then refuse clause paragraph
  return own

/-- An expression whose value nobody wants (C23 6.3.3.2p1). -/
def discarded (own : Typed) : Translate Expr := do
  -- An lvalue is evaluated, too: what it designates is determined (C23 6.3.3.2p1/2).
  let own ← match own.type with
    | .array .. | .function .. => pure own
    | type => if own.isPlace && (type.isVoid || !(← isComplete type)) then pure own else valueOf own
  return own.expr

/-- The value of an integer constant expression (C23 6.6p8). One that isn't any breaks the constraint at the given place; one without a value breaks that of C23 6.6p4. -/
def integerValue (own : Typed) (clause : String) (paragraph : Nat) : Translate Int := do
  let own ← valueOf own
  if !own.type.isInteger then refuse clause paragraph
  if !own.known.isInteger && !own.known.isExtended then refuse clause paragraph
  match own.known.value with
  | some (.integer n) => return n
  | _ => refuse "6.6" 4

end Translate

end IsoC
