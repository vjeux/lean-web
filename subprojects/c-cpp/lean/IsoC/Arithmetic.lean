import IsoC.Representation

/-!
# What the operators compute

The values of the operators of C23 6.5.3 to 6.5.16 for operands that have been converted already, and the conversions between arithmetic types (C23 6.3.2). Nothing here looks at an object. What has no value stops with the paragraph that
leaves it undefined.
-/

namespace IsoC

open Floating (Number Mode Exceptions Format)

inductive Unary where
  /-- C23 3.4p1/2 -/
  | negate
  | complement
  | not
deriving DecidableEq, Repr, Inhabited, Hashable

/-- The operators with two operands that compute a value (C23 6.5.6 to 6.5.13). -/
inductive Binary where
  | multiply
  | divide
  | remainder
  | add
  | subtract
  | shiftLeft
  | shiftRight
  | less
  | greater
  | lessEqual
  | greaterEqual
  | equal
  | unequal
  | and
  | xor
  | or
deriving DecidableEq, Repr, Inhabited, Hashable

/-- Whether an operator gives 1 or 0 (C23 6.5.9p7, 6.5.10p4). -/
def Binary.isComparison : Binary → Bool
  | .less | .greater | .lessEqual | .greaterEqual | .equal | .unequal => true
  | _ => false

/-- Whether it is one of those whose operands are promoted each by itself (C23 6.5.8p3). -/
def Binary.isShift : Binary → Bool
  | .shiftLeft | .shiftRight => true
  | _ => false

/-- What an operator finds of the order of its operands; none where one of them is a NaN, which is unequal to everything (C23 6.5.9p7/1, 6.5.10p4/1, 6.5.10p4/2, 6.5.10p4/4). -/
def Binary.holds : Binary → Option Ordering → Bool
  | .less, order => order = some .lt
  | .greater, order => order = some .gt
  | .lessEqual, order => order = some .lt || order = some .eq
  | .greaterEqual, order => order = some .gt || order = some .eq
  | .equal, order => order = some .eq
  | .unequal, order => order ≠ some .eq
  | _, _ => false

/-- C23 6.3.3.3p3/2 -/
def nullPointer (profile : Profile) : Value := .pointer { address := profile.storage.null }

/-- The value of an object of a type after default initialization (C23 6.7.11p11/2 to 6.7.11p11/5, 6.7.11p11/7): zero, a null pointer, or bytes that are all zero. -/
def zeroValue (profile : Profile) (tags : Tags) (type : Ty) : Value :=
  match type.nonAtomic with
  | .floating own => .floating (.zero (profile.format own))
  | .complex own => .complex (.zero (profile.format own)) (.zero (profile.format own))
  | .imaginary own => .imaginary (.zero (profile.format own))
  | .pointer _ => .pointer { address := profile.storage.null }
  | .nullptr => .nullptr
  | .record _ | .array .. => .bytes (List.replicate (((extent? profile tags type).map (·.size)).getD 0) (.value 0))
  | _ => .integer 0

/-- A value with the exceptions that were raised for it. -/
abbrev Computed := Except Stop (Value × Exceptions)

/-- 1 or 0 of type `int`, as relations and logical operators give it (C23 6.5.9p7, 6.5.10p4). -/
def truthValue (holds : Bool) : Value := .integer (if holds then 1 else 0)

/-- An integer that is the result of an operation: modulo 2^N for an unsigned type (C23 6.2.5p11/3), and nothing at all where a signed type can't represent it (C23 6.5.1p5). -/
def integerResult (profile : Profile) (type : IntegerType) (n : Int) : Except Stop Int :=
  if profile.integers.represents type n then .ok n
  else if profile.integers.isSigned type then undefined "6.5.1" 5
  else .ok (n % 2 ^ profile.integers.width type)

/-- The bits of an integer as a number without a sign, and back: those of two's complement, as operators for bits see them (C23 6.5.1p4/2, 6.5.11p4, 6.5.12p4, 6.5.13p4). -/
def bitwise (profile : Profile) (type : IntegerType) (own : Nat → Nat → Nat) (x y : Int) : Int :=
  let width := profile.integers.width type
  let result := own (x % 2 ^ width).toNat (y % 2 ^ width).toNat % 2 ^ width
  if profile.integers.isSigned type && 2 ^ (width - 1) ≤ result then (result : Int) - 2 ^ width else result

/-- C23 6.5.6 to 6.5.13, 6.5.6p5, 6.5.6p6/1, 6.5.6p7/1, 6.5.7p6, 6.5.7p7, 6.5.8p3/3, 6.5.8p4/1 to 6.5.8p4/3, 6.5.8p5/1, 6.5.8p5/2 for integers of the same type; the operands of a shift can have two. -/
def integerBinary (profile : Profile) (operator : Binary) (type : IntegerType) (x y : Int) : Except Stop Int := do
  let width := profile.integers.width type
  match operator with
  | .multiply => integerResult profile type (x * y)
  | .add => integerResult profile type (x + y)
  | .subtract => integerResult profile type (x - y)
  | .divide | .remainder =>
    if y = 0 then undefined "6.5.6" 6
    -- Where the quotient can't be represented, neither of the two has a value (C23 6.5.6p7/2).
    if !profile.integers.represents type (Int.tdiv x y) then undefined "6.5.6" 7
    return if operator = .divide then Int.tdiv x y else Int.tmod x y
  | .shiftLeft | .shiftRight =>
    if y < 0 ∨ width ≤ y then undefined "6.5.8" 3
    if operator = .shiftLeft then
      if !profile.integers.isSigned type then return x * 2 ^ y.toNat % 2 ^ width
      if x < 0 || !profile.integers.represents type (x * 2 ^ y.toNat) then undefined "6.5.8" 4
      return x * 2 ^ y.toNat
    else if 0 ≤ x then return x / 2 ^ y.toNat
    else return profile.integers.shiftedRight x y.toNat
  | .and => return bitwise profile type Nat.land x y
  | .xor => return bitwise profile type Nat.xor x y
  | .or => return bitwise profile type Nat.lor x y
  | other => return if other.holds (some (compare x y)) then 1 else 0

/-- How an operation rounds: as the mode says, which a program can change, with what the profile has for the rest. -/
def Profile.mode (profile : Profile) (direction : Floating.Direction) : Mode :=
  { direction, isTinyBefore := profile.floating.isTinyBefore, isNanNegative := profile.floating.isNanNegative }

/-- A number as arithmetic takes it: a subnormal one is zero where the profile says so (C23 5.3.5.3.3p14/1). -/
def Profile.operand (profile : Profile) (format : Format) (x : Number) : Number :=
  match x with
  | .finite s c _ => if profile.floating.flushesSubnormals && c ≠ 0 && Floating.digits format.base c < format.precision && format.base = 2 then .zero format s else x
  | _ => x

/-- A result that was rounded, and the numbers next to it, as far as an implementation can miss it (C23 5.3.5.3.3p20/1): it says that by so many units in the last place, and a question says by how many. An exact one is never missed. -/
def near (format : Format) (units : Nat) (own : Number × Exceptions) : Open (Number × Exceptions) := do
  if units = 0 || !own.2.inexact then return own
  let distance ← ask "5.3.5.3.3" 20 (2 * units + 1)
  return ((List.range ((distance + 1) / 2)).foldl (fun x _ => if distance % 2 = 1 then Floating.nextUp format x else Floating.nextDown format x) own.1, own.2)

/-- The same for what an operation has computed in a type, and for a conversion to one. -/
def nearOf (profile : Profile) (units : Nat) (type : Ty) (own : Value × Exceptions) : Open (Value × Exceptions) := do
  let some real := type.correspondingReal | return own
  -- The types of ISO/IEC 60559 have none of this (C23 H.4.2p2/2, H.6p2).
  if !real.isStandard then return own
  let format := profile.format real
  match own.1 with
  | .floating x => return ← (fun (x, flags) => (.floating x, flags)) <$> near format units (x, own.2)
  | .imaginary x => return ← (fun (x, flags) => (.imaginary x, flags)) <$> near format units (x, own.2)
  | .complex x y =>
    let (x, _) ← near format units (x, own.2)
    let (y, _) ← near format units (y, own.2)
    return (.complex x y, own.2)
  | _ => return own

/-- C23 6.5.6, 6.5.7, 6.5.9 and 6.5.10 for two numbers of the same floating type, as ISO/IEC 60559 has them (C23 F.3p1/33 to F.3p1/36). Without Annex F a division by zero, and a result that can't be represented, have no meaning (C23
6.5.6p6/2, 6.5.1p5, 6.5.1p9, F.3p1/52, F.3p1/53, F.3p1/55 to F.3p1/58, F.3p1/60 to F.3p1/63, F.9.4p1/1, F.9.4p1/2, 5.3.5.3.4p11/8). -/
def floatingBinary (profile : Profile) (direction : Floating.Direction) (operator : Binary) (type : FloatingType) (x y : Number) : Computed := do
  let format := profile.format type
  let mode := profile.mode direction
  let (x, y) := (profile.operand format x, profile.operand format y)
  let made (own : Number × Exceptions) : Computed := do
    if !profile.floating.isIec60559 && (own.2.overflow || own.2.invalid) then undefined "6.5.1" 5
    return (.floating own.1, own.2)
  match operator with
  | .multiply => made (Floating.multiply format mode x y)
  | .add => made (Floating.add format mode x y)
  | .subtract => made (Floating.subtract format mode x y)
  | .divide =>
    if y.isZero && !profile.floating.isIec60559 then undefined "6.5.6" 6
    made (Floating.divide format mode x y)
  | other =>
    if !other.isComparison then unsupported "6.5.1" 4
    let order := Floating.compareNumbers format.base x y
    -- The relational operators raise invalid for a NaN, and the two for equality only for a signaling one (C23 7.12.18.1p1/5, F.9.4p1).
    let isInvalid := if other = .equal || other = .unequal then x.isSignaling || y.isSignaling else order.isNone
    return (truthValue (other.holds order), { invalid := isInvalid })

/-- The parts of a number of any domain. -/
def partsOf : Value → Option (Number × Number)
  | .complex re im => some (re, im)
  | _ => none

/-- C23 6.5.6, 6.5.7 and 6.5.10 for two complex numbers, as the usual formulas say, with the properties that C23 G.5.2p4/1 to G.5.2p4/5 asks for: an infinite factor or dividend gives an infinity, and an infinite divisor a zero (C23
6.5.10p5/3). -/
def complexBinary (profile : Profile) (direction : Floating.Direction) (operator : Binary) (type : FloatingType) (x y : Number × Number) : Computed := do
  let format := profile.format type
  let mode := profile.mode direction
  let ((a, b), (c, d)) := (x, y)
  let both (own : (Number × Exceptions) × (Number × Exceptions)) : Computed :=
    return (.complex own.1.1 own.2.1, own.1.2.union own.2.2)
  match operator with
  | .add => both (Floating.add format mode a c, Floating.add format mode b d)
  | .subtract => both (Floating.subtract format mode a c, Floating.subtract format mode b d)
  | .equal | .unequal =>
    let (one, other) := (Floating.compareNumbers format.base a c, Floating.compareNumbers format.base b d)
    let isSame := one = some .eq && other = some .eq
    return (truthValue (isSame == (operator = .equal)), { invalid := [a, b, c, d].any (·.isSignaling) })
  | .multiply =>
    let times (x y : Number) := Floating.multiply format mode x y
    let ((ac, e₁), (bd, e₂), (ad, e₃), (bc, e₄)) := (times a c, times b d, times a d, times b c)
    let (re, e₅) := Floating.subtract format mode ac bd
    let (im, e₆) := Floating.add format mode ad bc
    let flags := [e₁, e₂, e₃, e₄, e₅, e₆].foldl Exceptions.union {}
    if re.isNan && im.isNan then
      match recovered format [a, b, c, d] [ac, bd, ad, bc] with
      | some [a, b, c, d] =>
        -- An infinity with the signs that the parts give.
        let (re, _) := Floating.subtract format mode (times a c).1 (times b d).1
        let (im, _) := Floating.add format mode (times a d).1 (times b c).1
        let great (x : Number) : Number := if x.isZero || x.isNan then (Floating.multiply format mode (.infinity false) x).1 else .infinity x.isNegative
        return (.complex (great re) (great im), flags)
      | _ => return (.complex re im, flags)
    return (.complex re im, flags)
  | .divide =>
    if c.isZero && d.isZero && !profile.floating.isComplexIec60559 then undefined "6.5.6" 6
    quotient format mode (a, b) (c, d)
  | _ => unsupported "6.5.1" 4
where
  /-- The factors with their infinite parts as ±1 and the others as ±0, where there is an infinite one, so that the product tells in which direction the infinity is. -/
  recovered (format : Format) (parts products : List Number) : Option (List Number) :=
    match parts with
    | [a, b, c, d] =>
      let one (x : Number) : Number := .withSign x.isNegative (Floating.ofInteger format {} 1).1
      let boxed (x : Number) : Number := if x.isInfinite then one x else .zero format x.isNegative
      let small (x : Number) : Number := if x.isNan then .zero format x.isNegative else x
      if a.isInfinite || b.isInfinite then
        let (c, d) := if c.isInfinite || d.isInfinite then (boxed c, boxed d) else (small c, small d)
        some [boxed a, boxed b, c, d]
      else if c.isInfinite || d.isInfinite then some [small a, small b, boxed c, boxed d]
      -- A product was too great although no factor was infinite.
      else if products.any (·.isInfinite) then some (parts.map small)
      else none
    | _ => none
  /-- The quotient of the exact numbers, rounded once in each part; and the special cases of C23 G.5.2p4. -/
  quotient (format : Format) (mode : Mode) (x y : Number × Number) : Computed := do
    let ((a, b), (c, d)) := (x, y)
    let isInfinite (z : Number × Number) := z.1.isInfinite || z.2.isInfinite
    let isFinite (z : Number × Number) := z.1.isFinite && z.2.isFinite
    let one (x : Number) : Number := .withSign x.isNegative (Floating.ofInteger format {} 1).1
    let boxed (x : Number) : Number := if x.isInfinite then one x else .zero format x.isNegative
    let times (x y : Number) := (Floating.multiply format mode x y).1
    let infinite (x : Number) : Number := (Floating.multiply format mode (.infinity false) x).1
    if c.isZero && d.isZero then
      if a.isNan && b.isNan then return (.complex a b, {})
      -- As 1/0 for a part that is a number, and as 0/0 for one that is zero (C23 G.5.2p5).
      let ofPart (x : Number) : Exceptions := { divideByZero := x.isFinite && !x.isZero, invalid := x.isZero || x.isSignaling }
      return (.complex (times (.infinity c.isNegative) a) (times (.infinity c.isNegative) b), (ofPart a).union (ofPart b))
    if isInfinite x && isFinite y then
      let (a, b) := (boxed a, boxed b)
      let (re, _) := Floating.add format mode (times a c) (times b d)
      let (im, _) := Floating.subtract format mode (times b c) (times a d)
      return (.complex (infinite re) (infinite im), {})
    if isFinite x && isInfinite y then
      let (c, d) := (boxed c, boxed d)
      let (re, _) := Floating.add format mode (times a c) (times b d)
      let (im, _) := Floating.subtract format mode (times b c) (times a d)
      let zero (x : Number) : Number := (Floating.multiply format mode (.zero format false) x).1
      return (.complex (zero re) (zero im), {})
    match a, b, c, d with
    | .finite sa ca qa, .finite sb cb qb, .finite sc cc qc, .finite sd cd qd =>
      let base := format.base
      let product (s s' : Bool) (c c' : Nat) (q q' : Int) : Floating.Exact := ⟨s != s', c * c', q + q', false⟩
      let sum (x y : Floating.Exact) := Floating.exactSum base mode.direction x y
      let minus (x : Floating.Exact) : Floating.Exact := { x with isNegative := !x.isNegative }
      let size := sum (product sc sc cc cc qc qc) (product sd sd cd cd qd qd)
      let over (x : Floating.Exact) : Number × Exceptions :=
        if x.coefficient = 0 then Floating.round format mode 0 x
        else Floating.round format mode 0 (Floating.exactQuotient base format.precision x.isNegative x.coefficient size.coefficient (x.exponent - size.exponent))
      let (re, e₁) := over (sum (product sa sc ca cc qa qc) (product sb sd cb cd qb qd))
      let (im, e₂) := over (sum (product sb sc cb cc qb qc) (minus (product sa sd ca cd qa qd)))
      return (.complex re im, e₁.union e₂)
    | _, _, _, _ =>
      let (nan, flags) := Floating.propagate mode [a, b, c, d]
      return (.complex nan nan, flags)

/-- The same where the operands are of different domains, or both imaginary: by the formulas of Tables G.1, G.2 and G.3, which take a part that isn't there as none and not as zero (C23 G.5.2p2/1 to G.5.2p2/4, G.5.2p3/1 to G.5.2p3/4,
G.5.3p2/1 to G.5.3p2/3). Two numbers from different domains are equal where they are as complex ones (C23 6.5.10p5/4). -/
def mixedBinary (profile : Profile) (direction : Floating.Direction) (operator : Binary) (type : FloatingType) (x y : Value) : Computed := do
  let format := profile.format type
  let mode := profile.mode direction
  let zero := Number.zero format
  let times (a b : Number) := Floating.multiply format mode a b
  let over (a b : Number) := Floating.divide format mode a b
  let isBack := operator = .subtract
  let signed (a : Number) : Number := if isBack then a.negate else a
  let sum (a b : Number) := if isBack then Floating.subtract format mode a b else Floating.add format mode a b
  let real (own : Number × Exceptions) : Computed := return (.floating own.1, own.2)
  let imaginary (own : Number × Exceptions) : Computed := return (.imaginary own.1, own.2)
  let both (re im : Number × Exceptions) : Computed := return (.complex re.1 im.1, re.2.union im.2)
  let alone (a : Number) : Number × Exceptions := (a, {})
  let whole : Value → Number × Number
    | .floating a => (a, zero)
    | .imaginary b => (zero, b)
    | .complex a b => (a, b)
    | _ => (zero, zero)
  match operator with
  | .multiply =>
    match x, y with
    | .floating a, .imaginary v => imaginary (times a v)
    | .imaginary b, .floating u => imaginary (times b u)
    | .imaginary b, .imaginary v => real (times b.negate v)
    | .floating a, .complex u v => both (times a u) (times a v)
    | .imaginary b, .complex u v => both (times b.negate v) (times b u)
    | .complex a b, .floating u => both (times a u) (times b u)
    | .complex a b, .imaginary v => both (times b.negate v) (times a v)
    | _, _ => unsupported "G.5.2" 2
  | .divide =>
    match x, y with
    | .floating a, .imaginary v => imaginary (over a.negate v)
    | .imaginary b, .floating u => imaginary (over b u)
    | .imaginary b, .imaginary v => real (over b v)
    | .complex a b, .floating u => both (over a u) (over b u)
    | .complex a b, .imaginary v => both (over b v) (over a.negate v)
    | x, y => complexBinary profile direction .divide type (whole x) (whole y)
  | .add | .subtract =>
    match x, y with
    | .floating a, .imaginary v => both (alone a) (alone (signed v))
    | .imaginary b, .floating u => both (alone (signed u)) (alone b)
    | .imaginary b, .imaginary v => imaginary (sum b v)
    | .floating a, .complex u v => both (sum a u) (alone (signed v))
    | .imaginary b, .complex u v => both (alone (signed u)) (sum b v)
    | .complex a b, .floating u => both (sum a u) (alone b)
    | .complex a b, .imaginary v => both (alone a) (sum b v)
    | _, _ => unsupported "G.5.3" 2
  | operator => complexBinary profile direction operator type (whole x) (whole y)

/-- The value of a binary operator for operands of this type; those of a shift have the type of the left one (C23 6.5.8p3/2). -/
def binaryValue (profile : Profile) (tags : Tags) (direction : Floating.Direction) (operator : Binary) (type : Ty) (x y : Value) : Computed := do
  match x, y with
  | .integer a, .integer b =>
    match tags.integer type with
    | some own => return (.integer (← integerBinary profile operator own a b), {})
    | none => unsupported "6.5.1" 4
  | .floating a, .floating b =>
    match type.correspondingReal with
    | some own => floatingBinary profile direction operator own a b
    | none => unsupported "6.5.1" 4
  | .complex a b, .complex c d =>
    match type.correspondingReal with
    | some own => complexBinary profile direction operator own (a, b) (c, d)
    | none => unsupported "6.5.1" 4
  | .nullptr, .nullptr => return (truthValue (operator = .equal), {})
  | .floating _, _ | .complex _ _, _ | .imaginary _, _ =>
    match type.correspondingReal with
    | some own => mixedBinary profile direction operator own x y
    | none => unsupported "6.5.1" 4
  | _, _ => unsupported "6.5.1" 4

/-- C23 6.5.4.4, for an operand that is promoted. The sign of a number changes without any exception (C23 F.3p11, 6.5.4.4p3/1, 6.5.4.4p3/2, 6.5.4.4p4/1 to 6.5.4.4p4/3, F.3p1/49, F.3p5, H.3p6/4, 5.3.5.3.3p28/5, 5.3.5.3.4p3/4). -/
def unaryValue (profile : Profile) (tags : Tags) (operator : Unary) (type : Ty) (x : Value) : Except Stop Value := do
  match operator, x with
  | .negate, .integer n =>
    match tags.integer type with
    | some own => return .integer (← integerResult profile own (-n))
    | none => unsupported "6.5.4.4" 3
  | .negate, .floating x => return .floating x.negate
  | .negate, .complex re im => return .complex re.negate im.negate
  | .negate, .imaginary x => return .imaginary x.negate
  | .complement, .integer n =>
    match tags.integer type with
    | some own => return .integer (bitwise profile own Nat.xor n (-1))
    | none => unsupported "6.5.4.4" 4
  | _, _ => unsupported "6.5.4.4" 1

/-- Whether a scalar value compares unequal to 0 (C23 6.5.4.4p5, 6.3.2.2p1). A null pointer is one that is made from nothing and has its address. -/
def isTrue (profile : Profile) : Value → Bool
  | .integer n => n ≠ 0
  | .floating x | .imaginary x => !x.isZero
  | .complex re im => !(re.isZero && im.isZero)
  | .pointer own => !(own.origin = .none && own.address = profile.storage.null)
  | _ => false

/-- A floating-point number in an integer type, with its exceptions, by the four sentences of C23 F.4. To `bool` it is compared with 0, and only a NaN that signals is heard (C23 F.4p1/1). An infinity, a NaN and a number whose integral part
the type can't represent raise “invalid”, and nobody knows the value (C23 F.4p1/2); without Annex F that is undefined (C23 6.3.2.4p1/2). Every other number loses what is behind its point (C23 F.4p1/3, 6.3.2.4p1/1, 6.3.2.4p2/1, 6.3.2.4p2/2).
“Inexact” says here that there was something: whether it is raised is unspecified, and `Machine.convert` asks for it (C23 F.4p1/4, H.4.2p1/1, H.4.2p1/2). -/
def floatingToInteger (profile : Profile) (type : IntegerType) (isDecimal : Bool) (base : Nat) (x : Number) : Except Stop (Option Int × Exceptions) := do
  if type = .bool then return (some (if x.isZero then 0 else 1), { invalid := x.isSignaling })
  let integral := match x with
    | .finite s c q => some (Floating.toInteger base .towardZero s c q)
    | _ => none
  match integral.filter fun (n, _) => profile.integers.represents type n with
  | some (n, hasFraction) => return (some n, { inexact := hasFraction })
  | none => if profile.floating.isIec60559 || isDecimal then return (none, { invalid := true }) else undefined "6.3.2.4" 1

/-- A value of an arithmetic type in another one (C23 6.3.2.2 to 6.3.2.7, G.4). None where nobody knows which value it is (C23 6.3.1p2, 6.3.2.4p3/1, 6.3.2.4p3/3, 6.3.2.6p1, 6.3.2.7p1, 6.3.2.7p2, F.4p1/1, G.4.1p1, G.4.2p1, G.4.2p2, G.4.3p1,
G.4.3p2, H.4.4p1/2, H.4.2p2/1). -/
def convertArithmetic (profile : Profile) (tags : Tags) (direction : Floating.Direction) (from_ to : Ty) (x : Value) : Except Stop (Option Value × Exceptions) := do
  let mode := profile.mode direction
  let format (type : Ty) : Format := (type.correspondingReal.map profile.format).getD .binary64
  let real (x : Number) : Except Stop (Option Value × Exceptions) := do
    let (own, flags) := Floating.convert (format from_) (format to) mode x
    -- Where a type has no infinity, a value outside of its range has no meaning (C23 6.3.2.5p2/2).
    if !profile.floating.isIec60559 && flags.overflow then undefined "6.3.2.5" 2
    return (some (.floating own), flags)
  -- To `bool`, or to an enumeration for which that is the type (C23 6.3.2.2p1).
  if !to.isFloating && tags.integer to.nonAtomic = some .bool then
    let isSignaling := match x with | .floating x | .imaginary x => x.isSignaling | .complex x y => x.isSignaling || y.isSignaling | _ => false
    return (some (truthValue (isTrue profile x)), { invalid := isSignaling })
  match to.nonAtomic, x with
  | .floating _, .integer n =>
    let (own, flags) := Floating.ofInteger (format to) mode n
    if !profile.floating.isIec60559 && flags.overflow then undefined "6.3.2.4" 3
    return (some (.floating own), flags)
  | .floating _, .floating x | .floating _, .complex x _ => real x
  | .floating _, .imaginary _ => return (some (.floating (.zero (format to))), {})
  | .complex _, .integer n =>
    let (own, flags) := Floating.ofInteger (format to) mode n
    return (some (.complex own (.zero (format to))), flags)
  | .complex _, .floating x =>
    let (own, flags) := Floating.convert (format from_) (format to) mode x
    return (some (.complex own (.zero (format to))), flags)
  | .complex _, .complex re im =>
    let ((re, e₁), (im, e₂)) := (Floating.convert (format from_) (format to) mode re, Floating.convert (format from_) (format to) mode im)
    return (some (.complex re im), e₁.union e₂)
  | .complex _, .imaginary x =>
    let (own, flags) := Floating.convert (format from_) (format to) mode x
    return (some (.complex (.zero (format to)) own), flags)
  | .imaginary _, .imaginary x | .imaginary _, .complex _ x =>
    let (own, flags) := Floating.convert (format from_) (format to) mode x
    return (some (.imaginary own), flags)
  | .imaginary _, _ => return (some (.imaginary (.zero (format to))), {})
  | own, x =>
    let some type := tags.integer own | unsupported "6.3.1" 1
    match x with
    | .integer n => return (some (.integer (← convertInteger profile.integers type n)), {})
    | .floating x | .complex x _ =>
      let isDecimal := (from_.correspondingReal.map (·.isDecimal)).getD false
      let (n, flags) ← floatingToInteger profile type isDecimal (format from_).base x
      return (n.map .integer, flags)
    | .imaginary _ => return (some (.integer 0), {})
    | _ => unsupported "6.3.1" 1

end IsoC
