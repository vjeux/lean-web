import IsoC.Implementation
import IsoC.Stop

/-!
# What types have to do with one another

How wide the integer types are and which one is higher than another (C23 6.2.6.2, 6.3.2.1), which types are compatible (C23 6.2.7), and to what type the operands of an operator are converted
(C23 6.3.2.8).
-/

namespace IsoC

/-- The width of an integer type, its sign among the bits (C23 6.2.6.2p1/4, 6.2.6.2p2/2). -/
def IntegerProfile.width (own : IntegerProfile) : IntegerType → Nat
  | .bool => 1
  | .char | .standard _ .signedChar => own.byteBits
  | .standard _ .short => own.widths.1
  | .standard _ .int => own.widths.2.1
  | .standard _ .long => own.widths.2.2.1
  | .standard _ .longLong => own.widths.2.2.2
  | .bitPrecise _ width => width
  | .extended _ number => own.extended.getD number 0

/-- Whether an integer type has negative values (C23 6.2.5p4 to 6.2.5p6). -/
def IntegerProfile.isSigned (own : IntegerProfile) : IntegerType → Bool
  | .bool => false
  | .char => own.isCharSigned
  | .standard isSigned _ | .bitPrecise isSigned _ | .extended isSigned _ => isSigned

/-- The least value of an integer type and the greatest one (C23 5.3.5.3.2p2, 5.3.5.3.2p3, 6.2.6.2p1/2, 6.2.6.2p2). -/
def IntegerProfile.least (own : IntegerProfile) (type : IntegerType) : Int :=
  if own.isSigned type then -(2 ^ (own.width type - 1) : Int) else 0

/-- C23 6.2.5p11/2 -/
def IntegerProfile.greatestOf (own : IntegerProfile) (type : IntegerType) : Int :=
  if own.isSigned type then 2 ^ (own.width type - 1) - 1 else 2 ^ own.width type - 1

/-- Whether a type has a value. -/
def IntegerProfile.represents (own : IntegerProfile) (type : IntegerType) (n : Int) : Bool :=
  own.least type ≤ n && n ≤ own.greatestOf type

namespace IntegerType

/-- The order of the standard types among themselves (C23 6.3.2.1p1/4, 6.3.2.1p1/10). -/
def order : IntegerType → Nat
  | .bool => 0
  | .char | .standard _ .signedChar => 1
  | .standard _ .short => 2
  | .standard _ .int => 3
  | .standard _ .long => 4
  | .standard _ .longLong => 5
  | _ => 0

/-- The integer conversion rank, as numbers that are compared one after the other: the width, then whether it is a standard type, and then the order among those (C23 6.3.2.1p1/1 to 6.3.2.1p1/3, 6.3.2.1p1/5, 6.3.2.1p1/7). That makes it a
total order of all types but for the sign, so that it is transitive (C23 6.3.2.1p1/13), and `T` and `unsigned T` have the same one (C23 6.3.2.1p1/6, 6.3.2.1p1/9). -/
def rank (profile : IntegerProfile) (type : IntegerType) : Nat × Nat × Nat :=
  let kind := match type with
    | .extended .. => if profile.isExtendedHigher then 1 else 0
    | .bitPrecise .. => if profile.isExtendedHigher then 0 else 1
    | _ => 2
  let order := match type with
    | .extended _ number => number
    | own => own.order
  -- The standard types are ordered by their names also where two are equally wide, and no wider one comes before one that isn't.
  (profile.width type, kind, order)

/-- Whether one type has a lower rank than another one (C23 6.3.2.1p1). -/
def isLower (profile : IntegerProfile) (a b : IntegerType) : Bool :=
  let ((w, k, o), (w', k', o')) := (a.rank profile, b.rank profile)
  w < w' || (w = w' && (k < k' || (k = k' && o < o')))

/-- The integer promotions (C23 6.3.2.1p2/1, 6.3.2.1p2/2, 6.3.2.1p2/6): what is not higher than `int` becomes one where that has all of its values, and an `unsigned int` otherwise; a bit-precise type stays as it is (C23 6.3.2.1p4/1). -/
def promoted (profile : IntegerProfile) (type : IntegerType) : IntegerType :=
  match type with
  | .bitPrecise .. => type
  | _ =>
    if isLower profile .int type then type
    else if profile.represents .int (profile.least type) && profile.represents .int (profile.greatestOf type) then .int
    else .unsignedInt

/-- The same for a bit-field, by how wide it is (C23 6.3.2.1p2/3, 6.3.2.1p2/4, 6.3.2.1p2/5). Of one whose type is none of those that the text names, its own type is kept. -/
def promotedBits (profile : IntegerProfile) (type : IntegerType) (bits : Nat) : IntegerType :=
  match type with
  | .bool | .standard _ .int =>
    let isSigned := profile.isSigned type
    let greatest : Int := if isSigned then 2 ^ (bits - 1) - 1 else 2 ^ bits - 1
    if profile.represents .int greatest then .int else .unsignedInt
  | own => own.promoted profile

/-- The type of a result of two integer operands, which are promoted first (C23 6.3.2.8p1/14 to 6.3.2.8p1/20). -/
def common (profile : IntegerProfile) (a b : IntegerType) : IntegerType :=
  let (a, b) := (a.promoted profile, b.promoted profile)
  if a = b then a
  else if profile.isSigned a = profile.isSigned b then (if isLower profile a b then b else a)
  else
    let (signed, other) := if profile.isSigned a then (a, b) else (b, a)
    if !isLower profile other signed then other
    else if profile.represents signed (profile.greatestOf other) then signed
    else signed.toUnsigned

end IntegerType

/-- The format of a real floating type (C23 F.2.1, H.2.2p3, H.2.4p2, 6.2.5p13/2). -/
def Profile.format (profile : Profile) : FloatingType → Floating.Format
  | .float => profile.floating.float
  | .double => profile.floating.double
  | .longDouble => profile.floating.longDouble
  | .decimal32 => .decimal32
  | .decimal64 => .decimal64
  | .decimal128 => .decimal128
  | .interchange width => (Floating.Format.binary width).getD .binary64
  | .decimalInterchange width => (Floating.Format.decimal width).getD .decimal64
  | .extended width => profile.floating.extendedFormat width
  | .decimalExtended width => profile.floating.decimalExtendedFormat width

/-- The types of Annex H that there are, beside the three decimal ones that are there without it (C23 H.2.5p6, H.2.2p3/1, H.2.2p3/2, H.2.2p3/4, H.2.2p5/1). -/
def FloatingProfile.further (own : FloatingProfile) : List FloatingType :=
  own.interchange.map .interchange ++ own.extended.map .extended ++ (if own.hasDecimal then own.decimalInterchange.map .decimalInterchange ++ own.decimalExtended.map .decimalExtended else [])

/-- Whether all numbers of one format are some of another one (C23 6.2.5p12/2). -/
def Floating.Format.isWithin (a b : Floating.Format) : Bool :=
  a.base = b.base && a.precision ≤ b.precision && a.greatest ≤ b.greatest && b.leastQuantum ≤ a.leastQuantum

/-- Of two real floating types the one that both operands are converted to (C23 6.3.2.8p1/7 to 6.3.2.8p1/12): the one with the greater set of values, and where both have the same, the one that stands first in the rules of C23 H.4.3p1/7 to
H.4.3p1/12. Where neither has all values of the other one there is none (C23 H.4.3p1/5, H.4.3p1/1, H.4.3p1/3, H.4.3p1/4, H.4.3p1/6). -/
def FloatingType.common (profile : Profile) (a b : FloatingType) : Except Stop FloatingType :=
  if a = b then .ok a
  else match (profile.format a).isWithin (profile.format b), (profile.format b).isWithin (profile.format a) with
    | true, false => .ok b
    | false, true => .ok a
    | false, false => undefined "H.4.3" 1
    | true, true => .ok (if standing a ≤ standing b then a else b)
where
  /-- The place in the order of those rules. -/
  standing : FloatingType → Nat
    | .interchange _ | .decimalInterchange _ | .decimal32 | .decimal64 | .decimal128 => 0
    | .longDouble => 1
    | .double => 2
    | .float => 3
    | .extended width | .decimalExtended width => if width = 128 then 4 else if width = 64 then 5 else 6

/-- The type in whose format operations and constants of a type are evaluated, by FLT_EVAL_METHOD and DEC_EVAL_METHOD (C23 5.3.5.3.3p26/2, 5.3.5.3.3p26/6 to 5.3.5.3.3p26/8, 5.3.5.3.4p2/4 to 5.3.5.3.4p2/6, H.3p2/1 to H.3p2/7, H.3p3/1 to
H.3p3/6): 0, 1 and 2 stand for three types of the text, a width for the interchange type with that, and one more for the extended type. Where a method says nothing, and for a type that isn't narrower, it is the type itself (C23 H.11.1p6/16,
H.11.1p6/17, H.11.1p7/1 to H.11.1p7/20). -/
def FloatingType.evaluated (profile : Profile) (type : FloatingType) : FloatingType :=
  let own := profile.floating
  let wider : Option FloatingType :=
    if type.isDecimal then
      match own.decimalEvaluation with
      | 0 => none
      | 1 => some .decimal64
      | 2 => some .decimal128
      | .ofNat n => if n % 2 = 0 then some (match n with | 32 => .decimal32 | 64 => .decimal64 | 128 => .decimal128 | n => .decimalInterchange n) else some (.decimalExtended (n - 1))
      | _ => none
    else if own.float.base ≠ 2 && !type.isStandard then some (own.evaluatesBinary type)
    else
      match own.evaluation with
      | 0 => some .float
      | 1 => some .double
      | 2 => some .longDouble
      | .ofNat n => if n % 2 = 0 then some (.interchange n) else some (.extended (n - 1))
      | _ => none
  match wider with
  | some other => if (profile.format type).isWithin (profile.format other) && !(profile.format other).isWithin (profile.format type) then other else type
  | none => type

/-- The same for an arithmetic type of any domain. -/
def Ty.evaluated (profile : Profile) : Ty → Ty
  | .floating own => .floating (own.evaluated profile)
  | .complex own => .complex (own.evaluated profile)
  | .imaginary own => .imaginary (own.evaluated profile)
  | own => own

/-- The usual arithmetic conversions (C23 6.3.2.8p1/4, 6.3.2.8p1/5): the types of two operands with arithmetic type after them, and the type of the result. Each operand keeps its type domain (C23 6.2.5p23/2), and the result is real where
both of them are, and otherwise complex (C23 6.3.2.8p1/2, 6.3.2.8p1/3). None where one is decimal and the other one isn't an integer and isn't decimal either (C23 6.3.2.8p1/6), which each operator refuses by its own constraint. -/
def usual (profile : Profile) (tags : Tags) (a b : Ty) : Except Stop (Option (Ty × Ty × Ty)) := do
  let inDomain (type : Ty) (real : FloatingType) : Ty := if type.isComplex then .complex real else if type.isImaginary then .imaginary real else .floating real
  let made (real : FloatingType) : Option (Ty × Ty × Ty) :=
    some (inDomain a real, inDomain b real, if a.isComplex || b.isComplex || a.isImaginary || b.isImaginary then .complex real else .floating real)
  let isReal := !(a.isComplex || b.isComplex || a.isImaginary || b.isImaginary)
  match a.correspondingReal, b.correspondingReal with
  | some x, some y => if x.isDecimal != y.isDecimal || (x.isDecimal && !isReal) then return none else return made (← x.common profile y)
  | some x, none | none, some x => if x.isDecimal && !isReal then return none else return made x
  | none, none =>
    match tags.integer a, tags.integer b with
    | some x, some y => let type : Ty := .integer (x.common profile.integers y); return some (type, type, type)
    | _, _ => return none

/-- The type of an operand after the integer promotions; other types stay as they are (C23 6.3.2.1p2/7). An enumeration has the rank of the type that it is compatible with (C23 6.3.2.1p1/11). -/
def promotedType (profile : Profile) (tags : Tags) (type : Ty) (bits : Option Nat) : Ty :=
  match tags.integer type with
  | some own => .integer (match bits with
    | some bits => own.promotedBits profile.integers bits
    | none => own.promoted profile.integers)
  | none => type.nonAtomic

/-! ## Compatible types -/

mutual

/-- Whether two types are compatible (C23 6.2.7p1/1, 6.2.7p1/2, 6.2.7p1/16, 6.7.3.3p13, 6.7.4.1p11, 6.7.7.2p2, 6.7.7.3p6/1, 6.7.7.4p14/1, 6.7.7.4p14/2). `assumed` are the pairs of structures and unions that are being compared: two that
refer to themselves are compatible unless something else tells them apart (C23 6.7.3.3p16/2). -/
def compatible (tags : Tags) (fuel : Nat) (assumed : List (Nat × Nat)) (a b : Ty) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    a = b || match a, b with
    | .qualified p x, .qualified q y => p = q && compatible tags fuel assumed x y
    | .atomic x, .atomic y => compatible tags fuel assumed x y
    | .pointer x, .pointer y => compatible tags fuel assumed x y
    | .array x n, .array y m =>
      compatible tags fuel assumed x y && (match n, m with
        -- Two sizes that are known are the same; whether others are is undefined when they aren't, which a run finds.
        | .known n, .known m => n = m
        | _, _ => true)
    | .function r ps v _, .function s qs w _ =>
      compatible tags fuel assumed r s && v = w && compatibleAll tags fuel assumed ps.toList qs.toList
    | .enumeration n, .enumeration m => sameEnumeration tags n m
    -- An enumeration is compatible with its underlying type (C23 6.7.3.3p13).
    | .enumeration n, .integer t | .integer t, .enumeration n => (tags.enumerations[n]?.bind (·.underlying)) = some t
    | .record n, .record m => assumed.contains (n, m) || sameRecord tags fuel ((n, m) :: assumed) n m
    | _, _ => false

/-- The types of the parameters, each without its qualifiers (C23 6.7.7.4p14/3). -/
def compatibleAll (tags : Tags) (fuel : Nat) (assumed : List (Nat × Nat)) (a b : List Ty) : Bool :=
  match fuel, a, b with
  | _, [], [] => true
  | fuel + 1, x :: xs, y :: ys => compatible tags fuel assumed x.unqualified y.unqualified && compatibleAll tags fuel assumed xs ys
  | _, _, _ => false

/-- Two structures or two unions with the same tag, whose members are the same by name, type, alignment and width (C23 6.2.7p1/3 to 6.2.7p1/9). In one translation unit both have to be complete and to have a tag, unless they are anonymous members
themselves, which count with their members (C23 6.2.7p1/11); of two units one can be incomplete, and both can be without a tag (C23 6.2.7p1/12 to 6.2.7p1/16). Only unions of two units can have their members in another order. -/
def sameRecord (tags : Tags) (fuel : Nat) (assumed : List (Nat × Nat)) (n m : Nat) (isAnonymous : Bool := false) : Bool :=
  match fuel, tags.records[n]?, tags.records[m]? with
  | fuel + 1, some a, some b =>
    if a.isUnion ≠ b.isUnion || a.tag ≠ b.tag || (a.tag.isNone && a.unit = b.unit && !isAnonymous) then false
    else match a.members, b.members with
      | some xs, some ys =>
        if a.isUnion && a.unit ≠ b.unit then xs.length = ys.length && sameInAnyOrder tags fuel assumed xs ys
        else sameMembers tags fuel assumed xs ys
      | _, _ => a.unit ≠ b.unit && a.tag.isSome
  | _, _, _ => false

/-- Members that correspond to each other (C23 6.2.7p1/4 to 6.2.7p1/7, 6.2.7p1/9). -/
def sameMember (tags : Tags) (fuel : Nat) (assumed : List (Nat × Nat)) (x y : Member) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    x.name = y.name && x.bits = y.bits && x.alignment = y.alignment && (compatible tags fuel assumed x.type y.type || (x.name.isNone && x.bits.isNone && match x.type, y.type with
      | .record n, .record m => sameRecord tags fuel assumed n m (isAnonymous := true)
      | _, _ => false))

/-- Whether the members of two structures or unions fit (C23 6.2.7p1). `assumed` has the types that are taken for compatible meanwhile, for a type can point to itself. -/
def sameMembers (tags : Tags) (fuel : Nat) (assumed : List (Nat × Nat)) (a b : List Member) : Bool :=
  match fuel, a, b with
  | _, [], [] => true
  | fuel + 1, x :: xs, y :: ys => sameMember tags fuel assumed x y && sameMembers tags fuel assumed xs ys
  | _, _, _ => false

/-- Whether each of some members has one of its own among others. Those with names have only one that it could be. -/
def sameInAnyOrder (tags : Tags) (fuel : Nat) (assumed : List (Nat × Nat)) (a b : List Member) : Bool :=
  match fuel, a with
  | _, [] => true
  | 0, _ => false
  | fuel + 1, x :: xs =>
    let (before, behind) := b.span fun y => !sameMember tags fuel assumed x y
    match behind with
    | _ :: behind => sameInAnyOrder tags fuel assumed xs (before ++ behind)
    | [] => false

/-- C23 6.2.7p1/10 -/
def sameEnumeration (tags : Tags) (n m : Nat) : Bool :=
  match tags.enumerations[n]?, tags.enumerations[m]? with
  | some a, some b =>
    a.tag = b.tag && a.isFixed = b.isFixed && (!a.isFixed || a.underlying = b.underlying) && match a.constants, b.constants with
      | some xs, some ys => xs.length = ys.length && xs.all ys.contains
      | _, _ => a.unit ≠ b.unit && a.tag.isSome
  | _, _ => false

end

/-- So deep are types at most that are compared; the text asks for twelve levels, and for 63 of structures in one another (C23 5.3.5.2p1/4, 5.3.5.2p1/23). -/
def deepest : Nat := 4096

/-- Whether two types are compatible (C23 6.2.7p1), with their qualifiers (C23 6.7.4.1p11). -/
def Tags.compatible (tags : Tags) (a b : Ty) : Bool :=
  IsoC.compatible tags deepest [] a b

/-- Whether two types are compatible but for their qualifiers (C23 6.2.7p1). -/
def Tags.compatibleUnqualified (tags : Tags) (a b : Ty) : Bool :=
  tags.compatible a.unqualified b.unqualified

/-- The composite type of two compatible ones (C23 6.2.7p3/1 to 6.2.7p3/6, 6.2.7p3/8 to 6.2.7p3/12, 6.2.7p3/14, 6.2.7p3/16). Of two structures, unions or enumerations it is one of the two (C23 6.2.7p4). -/
def composite (profile : Profile) (tags : Tags) (fuel : Nat) (a b : Ty) : Ty :=
  match fuel with
  | 0 => a
  | fuel + 1 =>
    if a = b then a
    else match a, b with
    | .qualified q x, .qualified _ y => .qualified q (composite profile tags fuel x y)
    | .atomic x, .atomic y => .atomic (composite profile tags fuel x y)
    | .pointer x, .pointer y => .pointer (composite profile tags fuel x y)
    | .array x n, .array y m =>
      let length := match n, m with
        | .known n, _ | _, .known n => Length.known n
        | .computed n, _ | _, .computed n => .computed n
        | .unsaid, _ | _, .unsaid => .unsaid
        | _, _ => .unknown
      .array (composite profile tags fuel x y) length
    | .function r ps v p, .function s qs _ q =>
      .function (composite profile tags fuel r s) (.ofList ((ps.toList.zip qs.toList).map fun (x, y) => composite profile tags fuel x y)) v (p.join q)
    -- Whether it is the enumeration or the integer type is up to the implementation (C23 6.2.7p3/15).
    | .enumeration _, .integer _ => if profile.translation.prefersEnumeration then a else b
    | .integer _, .enumeration _ => if profile.translation.prefersEnumeration then b else a
    -- One that is complete satisfies what is asked of the other one.
    | .record n, .record _ => if (tags.members n).isSome then a else b
    | _, _ => a

/-- The composite type of two that are compatible; whether one depends on the size of a variable length array that is never computed is a matter of the run (C23 6.2.7p3/7). -/
def compositeOf (profile : Profile) (tags : Tags) (a b : Ty) : Ty :=
  composite profile tags deepest a b

/-- Whether a type is complete: one of which its size is known (C23 6.2.5p1/4, 6.2.5p27, 6.2.5p18/2, 6.2.5p25/17). -/
def isComplete (tags : Tags) (fuel : Nat) : Ty → Bool
  | .void | .function .. => false
  | .array element length => length ≠ .unknown && (match fuel with
    | 0 => true
    | fuel + 1 => isComplete tags fuel element)
  | .record number => (tags.members number).isSome
  | .enumeration number => (tags.enumerations[number]?.bind (·.underlying)).isSome
  | .atomic type | .qualified _ type => (match fuel with
    | 0 => true
    | fuel + 1 => isComplete tags fuel type)
  | _ => true

/-- Whether a type is complete (C23 6.2.5p1, 6.2.5p27). -/
def Tags.isComplete (tags : Tags) (type : Ty) : Bool :=
  IsoC.isComplete tags deepest type

/-- The object types are all but the function types (C23 6.2.5p1/3). -/
def Ty.isObject (type : Ty) : Bool :=
  !type.isFunction

/-- Whether a declarator of a type has the size of a variable length array somewhere (C23 6.7.7.1p3/2, 6.7.7.1p3/3). -/
def Ty.isVariablyModified : Ty → Bool
  | .array element length => (match length with | .computed _ | .unsaid => true | _ => false) || element.isVariablyModified
  | .pointer to => to.isVariablyModified
  | .function result .. => result.isVariablyModified
  | .atomic type | .qualified _ type => type.isVariablyModified
  | _ => false

/-- Whether an array has a length that is computed, or elements of such a type (C23 6.7.7.3p5). -/
def Ty.isVariableLength : Ty → Bool
  | .array element length => (match length with | .computed _ | .unsaid => true | _ => false) || element.isVariableLength
  | .qualified _ type => type.isVariableLength
  | _ => false

/-! ## Integer values -/

/-- An integer in another integer type (C23 6.3.2.2p1, 6.3.2.3, 3.28p1, 6.3.2.3p1, 6.3.2.3p2). -/
def convertInteger (profile : IntegerProfile) (to : IntegerType) (n : Int) : Except Stop Int :=
  if to = .bool then .ok (if n = 0 then 0 else 1)
  else if profile.represents to n then .ok n
  else if !profile.isSigned to then .ok (n % 2 ^ profile.width to)
  else match profile.overflowed (profile.width to) n with
    | some own => .ok own
    | none => unsupported "6.3.2.3" 3

end IsoC
