import IsoC.Text

/-!
# The types of C

C23 6.2.5. What a type is, without what an implementation chooses of it: how wide it is and how it is stored are in `IsoC.Implementation`.
-/

namespace IsoC

/-- The five standard signed integer types (C23 6.2.5p4/1). -/
inductive Standard where
  | signedChar
  | short
  | int
  | long
  | longLong
deriving DecidableEq, Repr, Hashable, Inhabited

/-- The integer types but for the enumerated ones (C23 6.2.5p22/1). Each signed type has an unsigned one that corresponds to it, and two of these are different types also where they are represented alike
(C23 6.2.5p8/1, 6.2.5p18/3). -/
inductive IntegerType where
  /-- It can have the values false and true (C23 6.2.5p2). It is one of the unsigned integer types (C23 6.2.5p8/2). -/
  | bool
  /-- It is neither signed nor unsigned char, and behaves as one of them, which one being up to the implementation (C23 6.2.5p20, 3.10.1p1/3). -/
  | char
  | standard (isSigned : Bool) (of : Standard)
  /-- `_BitInt(N)` and `unsigned _BitInt(N)`. Each N is another type (C23 6.2.5p5/1, 6.2.5p5/2, 6.2.5p8/4). -/
  | bitPrecise (isSigned : Bool) (width : Nat)
  /-- One that an implementation has beside these, by its number there (C23 6.2.5p6/1, 6.2.5p8/3). -/
  | extended (isSigned : Bool) (number : Nat)
deriving DecidableEq, Repr, Hashable, Inhabited

namespace IntegerType

abbrev signedChar : IntegerType := .standard true .signedChar
abbrev unsignedChar : IntegerType := .standard false .signedChar
abbrev short : IntegerType := .standard true .short
abbrev unsignedShort : IntegerType := .standard false .short
abbrev int : IntegerType := .standard true .int
abbrev unsignedInt : IntegerType := .standard false .int
abbrev long : IntegerType := .standard true .long
abbrev unsignedLong : IntegerType := .standard false .long
abbrev longLong : IntegerType := .standard true .longLong
abbrev unsignedLongLong : IntegerType := .standard false .longLong

/-- How our headers write an extended type, of which the text has no name, and a constant that has it. Names that begin with two underscores belong to the implementation (C23 7.1.3p1, 6.2.5p6/1). -/
def extendedName (isSigned : Bool) (number : Nat) : String := s!"__iso_extended_{if isSigned then "s" else "u"}{number}"
def extendedSuffix (isSigned : Bool) (number : Nat) : String := "__iso_" ++ (if isSigned then "s" else "u") ++ toString number

/-- The first `count` of these types, each with its sign. -/
def extendedOnes (count : Nat) : List (Bool × Nat) := (List.range count).flatMap fun number => [(true, number), (false, number)]

/-- The type that corresponds to a signed one; an unsigned one is itself (C23 6.2.5p8/1). -/
def toUnsigned : IntegerType → IntegerType
  | .standard _ of => .standard false of
  | .bitPrecise _ width => .bitPrecise false width
  | .extended _ number => .extended false number
  | own => own

/-- The signed type that corresponds to an integer type (C23 6.2.5p9). -/
def toSigned : IntegerType → IntegerType
  | .standard _ of => .standard true of
  | .bitPrecise _ width => .bitPrecise true width
  | .extended _ number => .extended true number
  | own => own

/-- `char`, `signed char` and `unsigned char` (C23 6.2.5p20/1). -/
def isCharacter : IntegerType → Bool
  | .char | .standard _ .signedChar => true
  | _ => false

end IntegerType

/-- The real floating types (C23 6.2.5p14, H.2.2p3/7, H.2.4p2/4), with those that Annex H adds. -/
inductive FloatingType where
  | float
  | double
  | longDouble
  | decimal32
  | decimal64
  | decimal128
  /-- `_FloatN`, whose format is the interchange format of that width (C23 H.2.2p3/6). -/
  | interchange (width : Nat)
  /-- `_DecimalN` for a width that isn't one of the three above (C23 H.2.2p3/5). -/
  | decimalInterchange (width : Nat)
  /-- `_FloatNx`: of a format that extends the one of that width (C23 H.2.4p1). -/
  | extended (width : Nat)
  | decimalExtended (width : Nat)
deriving DecidableEq, Repr, Hashable, Inhabited

/-- The words that name a type (C23 6.2.5p12/1, 6.2.5p13/1, H.2.2p3, H.2.4p2/1). -/
def FloatingType.words : FloatingType → String
  | .float => "float"
  | .double => "double"
  | .longDouble => "long double"
  | .decimal32 => "_Decimal32"
  | .decimal64 => "_Decimal64"
  | .decimal128 => "_Decimal128"
  | .interchange width => s!"_Float{width}"
  | .extended width => s!"_Float{width}x"
  | .decimalInterchange width => s!"_Decimal{width}"
  | .decimalExtended width => s!"_Decimal{width}x"

/-- What a constant of a type has behind its digits (C23 6.4.5.3p5/3 to 6.4.5.3p5/7, H.5.2p5). -/
def FloatingType.suffix : FloatingType → String
  | .float => "F"
  | .double => ""
  | .longDouble => "L"
  | .decimal32 => "DF"
  | .decimal64 => "DD"
  | .decimal128 => "DL"
  | .interchange width => s!"F{width}"
  | .extended width => s!"F{width}x"
  | .decimalInterchange width => s!"D{width}"
  | .decimalExtended width => s!"D{width}x"

/-- `_Decimal32`, `_Decimal64` and `_Decimal128` (C23 6.2.5p13/1), and the decimal ones of Annex H. -/
def FloatingType.isDecimal : FloatingType → Bool
  | .decimal32 | .decimal64 | .decimal128 | .decimalInterchange _ | .decimalExtended _ => true
  | _ => false

/-- `float`, `double` and `long double` (C23 6.2.5p12/1). -/
def FloatingType.isStandard : FloatingType → Bool
  | .float | .double | .longDouble => true
  | _ => false

/-- What can be said of a type beside what it is (C23 6.2.5p31/2). `_Atomic` makes another type of it (C23 6.2.5p32). -/
structure Qualifiers where
  isConst : Bool := false
  isVolatile : Bool := false
  isRestrict : Bool := false
deriving DecidableEq, Repr, Hashable, Inhabited

namespace Qualifiers

/-- No qualifier. -/
def none : Qualifiers := {}

/-- Having a qualifier twice is as having it once (C23 6.7.4.1p6/1). -/
def union (a b : Qualifiers) : Qualifiers :=
  ⟨a.isConst || b.isConst, a.isVolatile || b.isVolatile, a.isRestrict || b.isRestrict⟩

/-- Whether it has all qualifiers of another one. -/
def hasAll (a b : Qualifiers) : Bool :=
  (a.isConst || !b.isConst) && (a.isVolatile || !b.isVolatile) && (a.isRestrict || !b.isRestrict)

end Qualifiers

/-- How many elements an array has (C23 6.2.5p25/4, 6.7.7.3p5). -/
inductive Length where
  | known (count : Nat)
  /-- `[]`: the type is incomplete (C23 6.2.5p27/1). -/
  | unknown
  /-- The value that an expression has when the declaration is reached: by its number among those of its function (C23 6.7.7.3p5/2). -/
  | computed (number : Nat)
  /-- `[*]`: one that isn't said, which only a parameter of a prototype can have (C23 6.7.7.3p4). -/
  | unsaid
deriving DecidableEq, Repr, Hashable, Inhabited

/-- What a function type says of its functions by an attribute (C23 6.7.13.8.2, 6.7.13.8.3, 6.7.13.8.1p1/2, 6.7.13.8.1p9). -/
inductive Property where
  | none
  /-- C23 6.7.13.8.2p1 -/
  | reproducible
  /-- C23 6.7.13.8.3p1 -/
  | unsequenced
deriving DecidableEq, Repr, Inhabited, Hashable

/-- One that says more holds for both (C23 6.2.7p3/13). -/
def Property.join : Property → Property → Property
  | .unsequenced, _ | _, .unsequenced => .unsequenced
  | .reproducible, _ | _, .reproducible => .reproducible
  | _, _ => .none

mutual

/-- A type. Structures, unions and enumerations are numbers, by which `Tags` has what they are, since each declaration of one is a type of its own (C23 6.2.5p21/2, 7.21.3p2/1, 7.21.3p2/3). -/
inductive Ty where
  /-- It has no values, and can't be completed (C23 6.2.5p24). -/
  | void
  | integer (type : IntegerType)
  | floating (type : FloatingType)
  /-- A number with a real and an imaginary part of this type (C23 6.2.5p15/1, 6.2.5p16/3, H.2.6p1/1, H.2.6p1/2). -/
  | complex (type : FloatingType)
  /-- Only Annex G has these, where an implementation supports them (C23 G.2p1, G.2p2/1, G.2p4/1, G.2p4/2, H.2.7p1/1, H.2.7p1/2). -/
  | imaginary (type : FloatingType)
  /-- `nullptr_t`, which has one value (C23 7.21.3p2). -/
  | nullptr
  | enumeration (number : Nat)
  /-- A structure or a union. -/
  | record (number : Nat)
  /-- Derived from the type that it refers to (C23 6.2.5p25/13). -/
  | pointer (to : Ty)
  /-- C23 6.2.5p25/2 -/
  | array (element : Ty) (length : Length)
  /-- What it returns, and the types of its parameters (C23 6.2.5p25/10). The property is no matter for which types are compatible (C23 6.7.13.8.1p3/2, 6.2.5p25/9). -/
  | function (result : Ty) (parameters : Parameters) (isVariadic : Bool) (property : Property := .none)
  /-- `_Atomic(T)` (C23 6.2.5p25/18, 6.2.5p32/1, 6.2.5p32/2). -/
  | atomic (type : Ty)
  /-- A qualified version of an unqualified type, which is another type of the same category (C23 6.2.5p31). -/
  | qualified (qualifiers : Qualifiers) (type : Ty)

/-- The types of the parameters of a function, in their order (C23 6.2.5p25). -/
inductive Parameters where
  | nil
  | cons (first : Ty) (rest : Parameters)

end

deriving instance DecidableEq for Ty, Parameters
deriving instance Repr for Ty, Parameters
deriving instance Hashable for Ty, Parameters
deriving instance Inhabited for Ty, Parameters

/-- The types of some parameters as a list. -/
def Parameters.toList : Parameters → List Ty
  | .nil => []
  | .cons first rest => first :: rest.toList

/-- The same back. -/
def Parameters.ofList : List Ty → Parameters
  | [] => .nil
  | first :: rest => .cons first (.ofList rest)

namespace Ty

/-- The basic types by their names (C23 6.2.5p3 to 6.2.5p14). -/
abbrev bool : Ty := .integer .bool
abbrev char : Ty := .integer .char
abbrev signedChar : Ty := .integer .signedChar
abbrev unsignedChar : Ty := .integer .unsignedChar
abbrev short : Ty := .integer .short
abbrev unsignedShort : Ty := .integer .unsignedShort
abbrev int : Ty := .integer .int
abbrev unsignedInt : Ty := .integer .unsignedInt
abbrev long : Ty := .integer .long
abbrev unsignedLong : Ty := .integer .unsignedLong
abbrev longLong : Ty := .integer .longLong
abbrev unsignedLongLong : Ty := .integer .unsignedLongLong
abbrev float : Ty := .floating .float
abbrev double : Ty := .floating .double
abbrev longDouble : Ty := .floating .longDouble

/-- The qualifiers of a type. An array is qualified as its elements are (C23 6.2.5p31/4). -/
def qualifiers : Ty → Qualifiers
  | .qualified own _ => own
  | .array element _ => element.qualifiers
  | _ => {}

/-- The unqualified version of a type (C23 6.2.5p31/1). -/
def unqualified : Ty → Ty
  | .qualified _ type => type
  | .array element length => .array element.unqualified length
  | own => own

/-- The version of a type with these qualifiers too. Those of an array are its elements' (C23 6.2.5p31/4, 6.7.4.1p10/1), and what a type is derived from is not qualified by them (C23 6.2.5p31/5). -/
def qualify (more : Qualifiers) : Ty → Ty
  | .qualified own type => if own.union more = {} then type else .qualified (own.union more) type
  | .array element length => .array (element.qualify more) length
  | own => if more = {} then own else .qualified more own

/-- Whether it is an atomic type (C23 6.2.5p25, 6.2.5p32). -/
def isAtomic (type : Ty) : Bool :=
  match type.unqualified with
  | .atomic _ => true
  | _ => false

/-- The type that an atomic one has in `_Atomic(T)`, without qualifiers; any other one is itself without them (C23 6.7.3.5p4). -/
def nonAtomic (type : Ty) : Ty :=
  match type.unqualified with
  | .atomic inner => inner.unqualified
  | own => own

/-- Whether it is `void`, qualified or not (C23 6.2.5p24). -/
def isVoid (type : Ty) : Bool :=
  type.unqualified = .void

/-- Whether it is a function type (C23 6.2.5p1). -/
def isFunction : Ty → Bool
  | .function .. => true
  | _ => false

/-- Whether it is an array type (C23 6.2.5p25). -/
def isArray : Ty → Bool
  | .array .. => true
  | _ => false

/-- The integer types: `char`, the signed and unsigned ones, and the enumerated ones (C23 6.2.5p22/1). -/
def isInteger (type : Ty) : Bool :=
  match type.nonAtomic with
  | .integer _ | .enumeration _ => true
  | _ => false

/-- The real floating types (C23 6.2.5p14). -/
def isRealFloating (type : Ty) : Bool :=
  match type.nonAtomic with
  | .floating _ => true
  | _ => false

/-- Whether it is a complex type (C23 6.2.5p17). -/
def isComplex (type : Ty) : Bool :=
  match type.nonAtomic with
  | .complex _ => true
  | _ => false

/-- Whether it is an imaginary type (C23 G.2). -/
def isImaginary (type : Ty) : Bool :=
  match type.nonAtomic with
  | .imaginary _ => true
  | _ => false

/-- The real and the complex ones, and the imaginary ones of Annex G (C23 6.2.5p15/3, G.2p2). -/
def isFloating (type : Ty) : Bool :=
  type.isRealFloating || type.isComplex || type.isImaginary

/-- The integer types and the real floating types (C23 6.2.5p22/2). -/
def isReal (type : Ty) : Bool :=
  type.isInteger || type.isRealFloating

/-- C23 6.2.5p23/1 -/
def isArithmetic (type : Ty) : Bool :=
  type.isInteger || type.isFloating

/-- Whether it is a pointer type (C23 6.2.5p25). -/
def isPointer (type : Ty) : Bool :=
  match type.nonAtomic with
  | .pointer _ => true
  | _ => false

/-- Whether it is `nullptr_t` (C23 7.21.3p1). -/
def isNullptr (type : Ty) : Bool :=
  type.nonAtomic = .nullptr

/-- The arithmetic types, the pointers and `nullptr_t` (C23 6.2.5p26/1). -/
def isScalar (type : Ty) : Bool :=
  type.isArithmetic || type.isPointer || type.isNullptr

/-- Whether it is a structure or a union type (C23 6.2.5p25). -/
def isRecord (type : Ty) : Bool :=
  match type.nonAtomic with
  | .record _ => true
  | _ => false

/-- What a pointer refers to (C23 6.2.5p25/13). -/
def referenced (type : Ty) : Option Ty :=
  match type.nonAtomic with
  | .pointer to => some to
  | _ => none

/-- `char`, `signed char` and `unsigned char`, qualified or not (C23 6.2.5p20/1). -/
def isCharacter (type : Ty) : Bool :=
  match type.unqualified with
  | .integer own => own.isCharacter
  | _ => false

/-- The corresponding real type of a floating type: itself, or that of the parts of a complex one (C23 6.2.5p16/1, 6.2.5p16/2). -/
def correspondingReal (type : Ty) : Option FloatingType :=
  match type.nonAtomic with
  | .floating own | .complex own | .imaginary own => some own
  | _ => none

end Ty

/-- A member of a structure or a union (C23 6.2.5p25/7, 6.2.5p25/8). -/
structure Member where
  /-- None for a bit-field without a name, and for an anonymous structure or union, whose members count as those of what it is in (C23 6.7.3.2p15). -/
  name : Option String
  type : Ty
  /-- How many bits a bit-field has. -/
  bits : Option Nat := none
  /-- The alignment that is asked for, where there is a specifier. -/
  alignment : Option Nat := none
deriving DecidableEq, Repr, Inhabited

/-- What a structure or a union is. -/
structure RecordType where
  isUnion : Bool
  tag : Option String
  /-- None as long as it is incomplete (C23 6.2.5p27/3). -/
  members : Option (List Member) := none
  /-- Whether its members are being read. -/
  isOpen : Bool := false
  /-- The number of the translation unit that declares it. -/
  unit : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- A set of named integer constant values (C23 6.2.5p21/1). -/
structure EnumerationType where
  tag : Option String
  /-- The integer type that it is compatible with; none as long as it is incomplete (C23 6.7.3.3p12, 6.7.3.3p13, 6.7.3.3p2/1 to 6.7.3.3p2/3). -/
  underlying : Option IntegerType := none
  /-- Whether the program says which type that is (C23 6.7.3.3p6). -/
  isFixed : Bool := false
  constants : Option (List (String × Int)) := none
  unit : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- What the structures, unions and enumerations of a program are, by their numbers. -/
structure Tags where
  records : Array RecordType := #[]
  enumerations : Array EnumerationType := #[]
deriving Repr, Inhabited

/-- The members of a structure or a union, where it is complete (C23 6.2.5p27). -/
def Tags.members (tags : Tags) (number : Nat) : Option (List Member) :=
  tags.records[number]?.bind (·.members)

/-- Whether that is a union. -/
def Tags.isUnion (tags : Tags) (number : Nat) : Bool :=
  (tags.records[number]?.map (·.isUnion)).getD false

/-- The integer type that an integer type or an enumeration is, or is compatible with (C23 6.3.2.8p1/13, 6.7.3.3p16/3, 6.7.3.3p16/4). -/
def Tags.integer (tags : Tags) (type : Ty) : Option IntegerType :=
  match type.nonAtomic with
  | .integer own => some own
  | .enumeration number => tags.enumerations[number]?.bind (·.underlying)
  | _ => none

end IsoC
