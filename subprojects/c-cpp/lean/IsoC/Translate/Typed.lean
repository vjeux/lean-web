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
  /-- An arithmetic constant expression (C23 6.6p10/1). -/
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
  /-- Another form that an implementation accepts (C23 6.6p14/1, 6.6p14/2). -/
  isExtended : Bool := false
  /-- Its value, where it is known. -/
  value : Option Value := none
  /-- Why it has no value, although its form is that of a constant expression. -/
  stop : Option Stop := none
deriving Repr, Inhabited

/-- Whether it is one of the constant expressions that an initializer can be (C23 6.6p9/1 to 6.6p9/7). -/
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
  /-- The type in whose format its value is, where that isn't its own one (C23 5.3.5.3.3p26, 6.3.2.4p3/4, 6.3.2.5p4, 6.3.2.8p2/1). -/
  wider : Option Ty := none
  /-- Where an initializer has been converted: its type and what was known of it before that, which an object with `constexpr` asks for (C23 6.7.2p5/4, 6.7.2p6). -/
  given : Option (Ty × Known) := none
deriving Repr, Inhabited

/-- A value that is known, as an expression. -/
def Typed.constant (value : Value) (type : Ty) (known : Known) : Typed :=
  { expr := .done (.value value), type, known := { known with value := some value } }

/-- An integer constant expression with this value. -/
def Typed.integer (n : Int) (type : Ty) : Typed :=
  .constant (.integer n) type { isInteger := true, isArithmetic := true }

/-- The type in whose format its value is. -/
def Typed.held (own : Typed) : Ty := own.wider.getD own.type

/-- A null pointer constant: an integer constant expression that is 0, one cast to `void *`, or `nullptr` (C23 6.3.3.3p3/1). -/
def Typed.isNullConstant (own : Typed) : Bool :=
  own.known.isNull || (own.known.isInteger && own.known.value = some (.integer 0))

namespace Translate

/-- The direction of rounding for what is computed at translation time in a type (C23 7.6.3p4/2). -/
def direction (profile : Profile) (pragmas : Pragmas) (type : Ty) : Floating.Direction := pragmas.earlyDirection profile.floating ((type.correspondingReal.map (·.isDecimal)).getD false)

/-! ## Values of objects -/

/-- The object of this function whose address is taken, so that it couldn't have been declared with `register` (C23 6.3.3.1p2/4). -/
def touch (own : Typed) : Translate Unit :=
  match own.object with
  | some (.automatic number) => modifyBody fun body => { body with objects := body.objects.modify number ({ · with isUntouched := false }) }
  | _ => pure ()

/-- What an lvalue, an array or a function becomes where it is used as a value (C23 6.3.3.1): an lvalue the value that the object has, without its qualifiers and the `_Atomic` of its type, an array a pointer to its first element, and a
function a pointer to itself (C23 6.3.3.1p2/1, 6.3.3.1p2/2, 6.3.3.1p3/1, 6.3.3.1p4/2, 6.7.4.1p5). -/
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

/-- What is known of a converted expression. `isCast` is whether the program asks for it (C23 6.6p8/2, 6.6p10/2). -/
def convertedKnown (from_ to : Ty) (known : Known) (isCast : Bool) : Translate Known := do
  let (profile, tags) := (← profile, ← tags)
  let pragmas := (← get).pragmas
  if to.isArithmetic && from_.isArithmetic then
    let result := known.value.map fun value => convertArithmetic profile tags (direction profile pragmas (if to.isFloating then to else from_)) from_ to value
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

/-- An expression converted to another type. One that has the type already stays as it is, unless its value has more range or precision than that: an assignment and a cast take it away (C23 6.3.1p1/3, 6.5.5p7, 5.3.5.3.3p26/3). -/
def converted (to : Ty) (own : Typed) (isCast : Bool := false) : Translate Typed := do
  let to := to.nonAtomic
  let held := own.held
  if own.type = to && held = to && !isCast then return own
  let known ← convertedKnown held to own.known isCast
  let own := { own with wider := none }
  if held = to then return { own with type := to, known := if isCast then known else own.known, isPlace := false, object := none, bits := none }
  let isLate := (← get).pragmas.isLate (← profile).floating.conversionAccuracy [held, to]
  match known.value with
  -- What is known stays known, as long as nothing has to happen for it.
  | some value => if !isLate then return { expr := .done (.value value), type := to, known }
  | none => pure ()
  return { expr := .node (.convert held to (← get).pragmas) [own.expr], type := to, known }

/-- An operand in the type in which its operator is evaluated: it has all the range and precision of its value there, and the type of the expression is another one (C23 5.3.5.3.3p26/1, H.3p2). -/
def operand (to : Ty) (own : Typed) : Translate Typed := do
  let to := to.nonAtomic
  let evaluated := to.evaluated (← profile)
  if evaluated = to then return ← converted to own
  -- Converted only from its own type to the common one, a value that is held in a wider format stays there.
  if own.held = evaluated then return { own with type := to, wider := some evaluated }
  let result ← converted evaluated own
  return { result with type := to, wider := some evaluated, known := { result.known with isInteger := false } }

/-- An operand after the integer promotions (C23 6.3.2.1p2). -/
def promoted (own : Typed) : Translate Typed := do
  let type := promotedType (← profile) (← tags) own.type own.bits
  if own.wider.isSome then return own
  converted type { own with bits := none }

/-- Why an operator has no result for a decimal operand beside one that is none. With a standard, a complex or an imaginary type that breaks the constraint of the operator, at the given place. With a real binary type of Annex H it breaks what this
annex says of the same operators (C23 H.4.3p1/2, H.6p3/1, H.6p4/1), and that is no constraint. -/
def mixedKinds (a b : Ty) (clause : String) (paragraph : Nat) : Stop :=
  let isOfAnnexH (own : Ty) : Bool := match own.nonAtomic.unqualified with | .floating type => !type.isDecimal && !type.isStandard | _ => false
  let ofAnnexH := match clause with
    | "6.5.6" | "6.5.7" | "6.5.9" | "6.5.10" | "6.5.17.3" => 3
    | "6.5.16" => 4
    | _ => 1
  if !(isOfAnnexH a || isOfAnnexH b) then .refused ⟨clause, paragraph⟩
  else if ofAnnexH = 1 then .undefined ⟨"H.4.3", 1⟩
  else .undefined ⟨"H.6", ofAnnexH⟩

/-- The usual arithmetic conversions of two operands with arithmetic type (C23 6.3.2.8p1). With imaginary operands the types are those of Annex G, and each operator has its own rules (C23 G.5, F.3p2/1). -/
def usualConversions (a b : Typed) (clause : String) (paragraph : Nat) : Translate (Typed × Typed × Ty) := do
  let (a, b) := (← promoted a, ← promoted b)
  match ← exactly (usual (← profile) (← tags) a.type b.type) with
  | some (left, right, type) => return (← operand left a, ← operand right b, type)
  | none => throw (mixedKinds a.type b.type clause paragraph)

/-! ## As if by assignment -/

/-- Whether pointers to these types can be assigned to one another, the first one from the second one (C23 6.5.17.2p1/4, 6.5.17.2p1/5): they are compatible but for their qualifiers, or one of them is `void` and the other one is an
object type, and the first one has all qualifiers of the second one. -/
def pointsAlike (to from_ : Ty) : Translate Bool := do
  let isLikely := (← tags).compatibleUnqualified to from_ || (to.isVoid && from_.isObject) || (from_.isVoid && to.isObject)
  return isLikely && to.qualifiers.hasAll from_.qualifiers

/-- The same expression, behind which the arrays of two types that have to be compatible are as long in the one as in the other (C23 6.7.7.3p6/2), where a length of them is computed. -/
def withLengths (a b : Ty) (own : Typed) : Typed :=
  if a.isVariablyModified || b.isVariablyModified then { own with expr := .node (.agree a b) [own.expr] } else own

/-- A value as an object of a type has it after an assignment (C23 6.5.17.2p2). Where no rule of C23 6.5.17.2p1/1 to 6.5.17.2p1/3, 6.5.17.2p1/6 to 6.5.17.2p1/8, 6.3.3.4p2, 6.5.5p3, F.6p0 allows it, the constraint at the given place is
broken. -/
def assigned (to : Ty) (own : Typed) (clause : String) (paragraph : Nat) (isReturn : Bool := false) : Translate Typed := do
  let to := to.nonAtomic
  let from_ := own.type.nonAtomic
  if to.isArithmetic && from_.isArithmetic then
    let result ← converted to own
    let floating := (← profile).floating
    -- C23 F.3p4/1, F.3p4/2
    let isConverted := if isReturn then floating.returnsByConversion else floating.assignsByConversion
    if isConverted && to.isFloating && own.type = to && own.held = to then return { result with expr := .node (.convert to to (← get).pragmas) [result.expr] } else return result
  else if to.isRecord then
    if (← tags).compatibleUnqualified to from_ then return { own with type := to } else refuse clause paragraph
  else match to.referenced, from_.referenced with
    | some x, some y =>
      if (← pointsAlike x y) then return withLengths x y (← converted to own)
      if own.isNullConstant then converted to own else refuse clause paragraph
    | some _, none => if own.isNullConstant || from_.isNullptr then converted to own else refuse clause paragraph
    | none, _ =>
      if to.isNullptr && (own.isNullConstant || from_.isNullptr) then return { own with expr := .comma (.node .forget [own.expr]) (.done (.value .nullptr)), type := .nullptr, known := { isNull := own.known.isConstant || own.isNullConstant, value := some .nullptr } }
      else if to = .bool && (from_.isPointer || from_.isNullptr) then converted to own
      else refuse clause paragraph

/-- An expression as a condition is evaluated: whether it compares unequal to 0 (C23 6.5.4.4p5, 6.8.5.2p2). It has to have scalar type, by the constraint at the given place. -/
def condition (own : Typed) (clause : String) (paragraph : Nat) : Translate Typed := do
  let own ← valueOf own
  if !own.type.isScalar then refuse clause paragraph
  let pragmas := (← get).pragmas
  -- A floating-point number is compared with 0, which a NaN that signals is heard by (C23 F.4p1/1, F.3p1/53).
  if own.type.isFloating && pragmas.accesses && own.known.value.isNone then
    let zero := (convertArithmetic (← profile) (← tags) .toNearest .int own.held (.integer 0)).toOption.bind (·.1)
    if let some zero := zero then return { own with expr := .node (.binary .unequal own.held pragmas) [own.expr, .done (.value zero)], type := .int, wider := none }
  return own

/-- An expression whose value nobody wants (C23 6.3.3.2p1/3). -/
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
