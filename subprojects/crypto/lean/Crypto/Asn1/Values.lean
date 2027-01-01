import Crypto.Asn1.Types
import Crypto.Asn1.Time
import Crypto.Asn1.Xml
import Crypto.Gen.Asn1.Pieces
import Crypto.Number.Modular

/-!
# Values

The abstract values of all types (X.680, 3.8.2), and how they are read from the two notations for them: the one of modules (X.680, 17.7 to
17.13) and XML (X.680, 17.8 and 17.10). What some items say depends on the type that governs them, so both take the type.

A comment names a sentence of the texts by its place and says in other words what it asks for (spec 003 FR14).
-/

namespace Crypto.Asn1

/-! ## Real numbers -/

/-- A value of REAL (X.680, 21.3): the special ones, both zeros, and M × B ^ E, where those of base 2 and those of base 10 are different values.
A number has one form here: `mantissa` ends with no zero in its base (X.680, C.3.2.5 e). -/
inductive Real where
  | plusInfinity | minusInfinity | notANumber | plusZero | minusZero
  | binary (mantissa exponent : Int)
  | decimal (mantissa exponent : Int)
deriving Repr, DecidableEq, Inhabited

/-- A mantissa and its exponent without what the mantissa can give to the exponent. -/
def normalized (base : Int) : (fuel : Nat) → Int × Int → Int × Int
  | 0, own => own
  | fuel + 1, (m, e) => if m != 0 && m % base = 0 then normalized base fuel (m / base, e + 1) else (m, e)

/-- M × B ^ E as a value: plus zero for no mantissa (X.680, 21.3, sentences 2 to 5). -/
def Real.of (isBinary : Bool) (mantissa exponent : Int) : Real :=
  if mantissa = 0 then .plusZero
  else
    let (m, e) := normalized (if isBinary then 2 else 10) (mantissa.natAbs.log2 + 1) (mantissa, exponent)
    if isBinary then .binary m e else .decimal m e

/-- `realnumber` as a value of base 10 (X.680, 21.8, sentence 1). -/
def Real.ofDigits (text : String) : Real :=
  let (whole, fraction, exponent) := realParts text
  .of false ((whole ++ fraction).foldl (fun n c => 10 * n + (c.toNat - 48)) 0 : Nat) (exponent - fraction.length)

/-- With a minus before it: minus zero for zero (X.680, 21.8, sentence 2). -/
def Real.negated : Real → Real
  | .plusZero => .minusZero
  | .minusZero => .plusZero
  | .plusInfinity => .minusInfinity
  | .minusInfinity => .plusInfinity
  | .notANumber => .notANumber
  | .binary m e => .binary (-m) e
  | .decimal m e => .decimal (-m) e

/-- The largest exponent, of either sign, for which a power of ten or two is worked out (docs/open-points.md, X.680, 21). A few octets can say one that no memory
has room for. -/
def mostExponent : Nat := 2 ^ 16

/-- Whether one positive number is up to another, `m · b ^ e ≤ n · c ^ f` with bases 2 and 10: with one base by the distance of the exponents, which is worked out
only while it is no longer than the mantissas; with two by how many bits they have, and by powers where that leaves it open. None where these would be too large. -/
def isUpToPositive (b : Nat) (m : Nat) (e : Int) (c : Nat) (n : Nat) (f : Int) : Option Bool :=
  if b = c then
    let d := (e - f).natAbs
    if f ≤ e then some (d ≤ n.log2 && m * b ^ d ≤ n) else some (m.log2 < d || m ≤ n * b ^ d)
  else
    -- Ten has between 3.3219 and 3.3220 bits: bounds of the logarithms of both numbers, ten thousand times as large.
    let bounds (base mantissa : Nat) (exponent : Int) : Int × Int :=
      let bits : Int := 10000 * mantissa.log2
      if base = 2 then (bits + 10000 * exponent, bits + 10000 + 10000 * exponent)
      else (bits + min (33219 * exponent) (33220 * exponent), bits + 10000 + max (33219 * exponent) (33220 * exponent))
    let (low, high) := bounds b m e
    let (least, most) := bounds c n f
    if high ≤ least then some true
    else if most < low then some false
    else if mostExponent < e.natAbs || mostExponent < f.natAbs then none
    else
      let up (base : Nat) (exponent : Int) : Nat := if 0 ≤ exponent then base ^ exponent.natAbs else 1
      let down (base : Nat) (exponent : Int) : Nat := if exponent < 0 then base ^ exponent.natAbs else 1
      some (m * up b e * down c f ≤ n * up c f * down b e)

/-- Where a value stands among all: minus infinity before all numbers, minus zero behind the negative ones and before plus zero, plus infinity
behind all numbers, and NOT-A-NUMBER last (X.680, 51.4.2, sentences 4 and 5). None for two numbers of different bases that are too large to tell (`isUpToPositive`). -/
def Real.isUpTo? (a b : Real) : Option Bool :=
  let place : Real → Nat
    | .minusInfinity => 0
    | .plusInfinity => 5
    | .notANumber => 6
    | .minusZero => 2
    | .plusZero => 3
    | .binary m _ | .decimal m _ => if m < 0 then 1 else 4
  let parts : Real → Option (Nat × Int × Int)
    | .binary m e => some (2, m, e)
    | .decimal m e => some (10, m, e)
    | _ => none
  if place a != place b then some (place a < place b)
  else match parts a, parts b with
    | some (base, m, e), some (other, n, f) =>
      if m < 0 then isUpToPositive other n.natAbs f base m.natAbs e else isUpToPositive base m.natAbs e other n.natAbs f
    | _, _ => some true

/-- A decimal number as one of base 2 (X.680, 21.8, sentence 3): the same number where there is one, for which 5 has to be a divisor as often as the
exponent is below zero, and else the nearest one whose mantissa has 53 bits, the even one of two. How exact that is, is a choice. None beyond
`mostExponent`. -/
def Real.asBinary? (own : Real) : Option Real :=
  match own with
  | .decimal _ e => if mostExponent < e.natAbs then none else some (inBinary own)
  | _ => some own
where
  inBinary : Real → Real
  | .decimal m e =>
    if 0 ≤ e then .of true (m * 5 ^ e.natAbs) e
    else
      let five : Nat := 5 ^ e.natAbs
      if m % five = 0 then .of true (m / five) e
      else
        let shift := 53 + five.log2 + 1 - m.natAbs.log2
        let scaled := m.natAbs * 2 ^ shift
        -- One bit or two more than are asked for, and then those that are left over.
        let count := (scaled / five).log2 + 1
        let unit : Nat := five * 2 ^ (count - 53)
        let (whole, rest) := (scaled / unit, scaled % unit)
        let whole := if unit < 2 * rest || 2 * rest = unit && whole % 2 = 1 then whole + 1 else whole
        .of true (if m < 0 then -(whole : Int) else whole) (e - shift + (count - 53 : Nat))
  | own => own

/-! ## Values of all types -/

/-- A value (X.680, 3.8.2). Characters are their numbers in ISO/IEC 10646; for the types of strings whose characters are those of registered
sets they are the octets of their encoding (X.680, 41, Table 8). -/
inductive Val where
  | boolean (own : Bool)
  | integer (own : Int)
  | enumerated (name : String)
  | real (own : Real)
  /-- The leading bit first (X.680, 22.2). -/
  | bits (own : List Bool)
  | octets (own : ByteArray)
  /-- What bits or octets are the encoding of, where the type says so (X.680, 22.19 and 23.9). -/
  | containing (own : Val)
  | null
  /-- The components that are there, by their names, in the order of the type. -/
  | components (own : List (String × Val))
  | list (own : List Val)
  /-- The values of a SET OF, whose order says nothing (X.680, 3.8.73). -/
  | bag (own : List Val)
  | choice (name : String) (own : Val)
  /-- The arcs of an object identifier, or of a relative one. -/
  | arcs (own : List Nat)
  /-- The labels of a resource identifier, or of a relative one. -/
  | labels (own : List String)
  | time (own : Time)
  | string (own : List Nat)
  /-- A value of any type, with the type (X.681, 14.8). -/
  | open_ (scope : Scope) (type : Ty) (own : Val)
  /-- A value of a type that nobody has said, by its encoding. -/
  | encoded (own : ByteArray)
  /-- What a newer version of a type has added and this one does not know: the encoding of an alternative, or the number of a value of an enumeration
  (X.680, 7.2). Components that nobody knows are a list of encodings with the name `...` (X.680, 7.1, c). -/
  | unknown (own : Val)
deriving Inhabited

mutual
/-- Whether two values of one type are the same. A component that is left out and has a default is taken in by who reads (X.680, 25.12); an open
type's values are compared without their types, which are the same where the object says so. -/
def Val.same : Val → Val → Bool
  | .boolean a, .boolean b => a == b
  | .integer a, .integer b => a == b
  | .enumerated a, .enumerated b => a == b
  | .real a, .real b => a == b
  | .bits a, .bits b => a == b
  | .octets a, .octets b => a == b
  | .containing a, .containing b => a.same b
  | .null, .null => true
  | .components a, .components b => a.length = b.length && Val.sameParts a b
  | .list a, .list b => Val.sameAll a b
  | .bag a, .bag b => a.length = b.length && Val.sameBag a b
  | .choice n a, .choice m b => n == m && a.same b
  | .arcs a, .arcs b => a == b
  | .labels a, .labels b => a == b
  | .time a, .time b => a.canonical == b.canonical
  | .string a, .string b => a == b
  | .open_ _ _ a, .open_ _ _ b => a.same b
  | .encoded a, .encoded b => a == b
  | .unknown a, .unknown b => a.same b
  | _, _ => false

/-- By their names, whatever their order: that of a set says nothing (X.680, 27.6), and that of a sequence is its type's. -/
def Val.sameParts : List (String × Val) → List (String × Val) → Bool
  | [], _ => true
  | (n, a) :: as, bs => (match bs.lookup n with
    | some b => a.same b
    | none => false) && Val.sameParts as bs

/-- Each of them with another one of the others. -/
def Val.sameBag : List Val → List Val → Bool
  | [], _ => true
  | a :: as, bs => match bs.findIdx? a.same with
    | some i => Val.sameBag as (bs.eraseIdx i)
    | none => false

def Val.sameAll : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && Val.sameAll as bs
  | _, _ => false
end

/-- A component of a value. -/
def Val.component? (own : Val) (name : String) : Option Val :=
  match own with
  | .components all => all.lookup name
  | .choice other value => if other == name then some value else none
  | _ => none

/-! ## Bits and octets -/

/-- The bits of a number, the most significant first. -/
def bitsOf (count n : Nat) : List Bool :=
  (List.range count).map fun i => n.testBit (count - 1 - i)

/-- Octets from bits, with zeros behind the last one up to a whole octet (X.680, 23.6). -/
def octetsOfBits (own : List Bool) : ByteArray := ⟨(go (own.length + 7) own).toArray⟩
where
  /-- The octets of bits, as long as there are some. -/
  go : (fuel : Nat) → List Bool → List UInt8
    | 0, _ | _, [] => []
    | fuel + 1, own => let next := own.take 8; (Number.ofBits (next ++ List.replicate (8 - next.length) false)).toUInt8 :: go fuel (own.drop 8)

/-- The bits of a string of half octets, the most significant one of each first (X.680, 22.17 and 23.7). -/
def bitsOfHex (text : String) : List Bool :=
  (digitsOf text).flatMap fun c => bitsOf 4 ((halfOctet? c).getD 0)

def bitsOfBinary (text : String) : List Bool :=
  (digitsOf text).map (· == '1')

/-- How many bits a value given by names can have here: the text sets no limit, and a list of bits takes memory for each (docs/open-points.md, X.680, 22.15). -/
def mostNamedBits : Nat := 2 ^ 20

/-- The bits that have these names set, and no more than up to the last of them (X.680, 22.15; the others are zero, and zeros at the end say
nothing, X.680, 22.7). None when a name is of no bit, or of one behind `mostNamedBits`. -/
def bitsNamed (named : List (String × Int)) (names : List String) : Option (List Bool) := do
  let places ← names.mapM fun name => (named.lookup name).map Int.toNat
  let last := places.foldl (fun n i => max n (i + 1)) 0
  if mostNamedBits < last then none
  return (List.range last).map places.contains

/-- Without the zeros at its end (X.680, 22.7; C.3.2.5 b). -/
def withoutZeros (own : List Bool) : List Bool :=
  (own.reverse.dropWhile (!·)).reverse

/-- The value of bits of a type: with names for some of them, the same whatever zeros are behind the last one (X.680, 22.7; G.2.5.3 to G.2.5.5), so that it has
none of them here. -/
def Kind.bitsOf (kind : Kind) (bits : List Bool) : List Bool :=
  match kind with
  | .bitString (_ :: _) => withoutZeros bits
  | _ => bits

/-! ## Characters -/

/-- The strings whose characters are those of ISO/IEC 10646, or some of them: group A (X.680, C.5.2). -/
def isUniversalString (name : String) : Bool :=
  ["UTF8String", "NumericString", "PrintableString", "IA5String", "VisibleString", "UniversalString", "BMPString"].contains name

/-- Whether a type of strings has a character: those of Tables 9 and 10 (X.680, 41.2 and 41.4); 0 to 127 for IA5String and 32 to 126 for
VisibleString, by their registered sets (X.680, 43.7 and 43.8); all of ISO/IEC 10646 (X.680, 41.6 and 41.16); and those of its first plane
without the cells with which others are addressed (X.680, 41.15). The other types have octets. -/
def hasCharacter (name : String) (code : Nat) : Bool :=
  match name with
  | "NumericString" => code = 32 || 48 ≤ code && code ≤ 57
  | "PrintableString" => code < 128 && ((Char.ofNat code).isAlphanum || " '()+,-./:=?".toList.contains (Char.ofNat code))
  | "IA5String" => code < 128
  | "VisibleString" => 32 ≤ code && code ≤ 126
  | "BMPString" => code < 65534 && !(0xD800 ≤ code && code ≤ 0xDFFF)
  | "UniversalString" | "UTF8String" => code < 2 ^ 31 && !(0xD800 ≤ code && code ≤ 0xDFFF)
  | _ => code < 256

/-- The characters of the smaller types in their canonical order (X.680, 43.5 and 43.6), and the place of one in it: its number, for all of
these are in the order of their numbers in ISO/IEC 10646 (X.680, 43.1 to 43.3, 43.7 and 43.8). -/
def alphabet (name : String) : List Nat :=
  (List.range 128).filter (hasCharacter name)

/-- The settings that a useful time type has, by its definition (X.680, 38.4.1 to 38.4.4). -/
def settingsOf (own : List Item) : List (String × String) :=
  (own.findSome? fun
    | .quoted text => readSettings (String.ofList (simplestring text))
    | _ => none).getD []

/-- Whether a time type has a value: each one is TIME with the settings of its definition (X.680, 38.4 and 38.4.5). -/
def Kind.hasTime (own : Kind) (value : Time) : Bool :=
  match own with
  | .date => value.has (settingsOf Gen.date)
  | .timeOfDay => value.has (settingsOf Gen.timeOfDay)
  | .dateTime => value.has (settingsOf Gen.dateTime)
  | .duration => value.has (settingsOf Gen.duration)
  | .time => true
  | _ => false

/-! ## Notation of modules -/

/-- The name before a value, and the value: what stands between commas in a sequence (X.680, 17.13). -/
def namedValue? : Written → Option (String × Written)
  | token :: more => match token.item with
    | .name name => some (name, more)
    | _ => none
  | [] => none

/-- The names that a type gives some of its values, which come before any reference of the same name (X.680, 19.12 and 20.11). -/
def Kind.hasName (own : Kind) (name : String) : Bool :=
  match own with
  | .integer named => (named.lookup name).isSome
  | .enumerated root more => ((root ++ more.getD []).lookup name).isSome
  | _ => false

/-- What bits or octets contain by a constraint, if it says so (X.682, 11.4 and 11.6): the type, and the rules by which it is encoded if they are said. -/
def Form.contents? (own : Form) : Option (Scope × Option Ty × Option Written) :=
  own.constraints.findSome? fun (scope, .mk constraint _) => match constraint with
    | .contents type by_ => some (scope, type, by_)
    | _ => none

/-- The components of a value in the order of its type, with what a default gives left for who asks. Each name is one of the type; in a sequence
they stand in its order (X.680, 25.20); all that are neither optional nor have a default are there (X.680, 25.20 and 27.9), those of a group
that was added only when one of the group is there (X.680, 25.13), and of what was added nothing without all before it (X.680, 25.15). -/
def checkComponents (own : Members) (isOrdered : Bool) (names : List String) : Result Unit := do
  let order := own.all.map (·.name)
  if let some name := names.find? fun name => !order.contains name then throw ⟨"25.20", s!"`{name}` is no component"⟩
  if !(twice names).isEmpty then throw ⟨"25.20", "a component stands there twice"⟩
  if isOrdered && names != order.filter names.contains then throw ⟨"25.20", "the components are not in their order"⟩
  let isRequired (one : Component) : Bool := one.presence matches .required
  if let some one := own.root.find? fun one => isRequired one && !names.contains one.name then
    throw ⟨"25.20", s!"`{one.name}` is not there"⟩
  let isThere (one : Addition) := one.components.any fun one => names.contains one.name
  for one in own.more.getD [] do
    if isThere one then
      if one.components.any fun one => isRequired one && !names.contains one.name then throw ⟨"25.13", "a group is there in part"⟩
  let additions := own.more.getD []
  for (one, i) in additions.zipIdx do
    if isThere one then
      if (additions.take i).any fun before => !isThere before && before.components.any isRequired then
        throw ⟨"25.15", "something that was added earlier is not there"⟩

/-- The numbers between braces, none if there is anything else. -/
def numbersOf (own : Written) : Option (List Nat) :=
  (commas (inside own)).mapM fun
    | [token] => match token.item with
      | .number text => decimal? text
      | _ => none
    | _ => none

/-- The characters of a string's notation: quoted characters, names of characters, quadruples and tuples, one or several of them between braces
(X.680, 41.8 to 41.14). `value?` looks up a name. -/
def charactersOf (name : String) (value? : Written → Result (List Nat)) (own : Written) : Result (List Nat) := do
  let one (own : Written) : Result (List Nat) := do
    match numbersOf own, own with
    | _, [token] => match token.item with
      | .quoted text => return (cstring text).map Char.toNat
      | _ => value? own
    | some [group, plane, row, cell], _ =>
      -- (X.680, 41.8, sentence 2; 41.12 and 41.13)
      if !["UniversalString", "UTF8String", "BMPString"].contains name then throw ⟨"41.8", "a quadruple is not for this type"⟩
      if 128 ≤ group || 256 ≤ plane || 256 ≤ row || 256 ≤ cell then throw ⟨"41.12", "a number of a quadruple is too large"⟩
      return [16777216 * group + 65536 * plane + 256 * row + cell]
    | some [column, row], _ =>
      -- (X.680, 41.8, sentence 3; 41.14)
      if name != "IA5String" then throw ⟨"41.8", "a tuple is not for this type"⟩
      if 8 ≤ column || 16 ≤ row then throw ⟨"41.14", "a number of a tuple is too large"⟩
      return [16 * column + row]
    | _, _ => value? own
  let list ← match own with
    | first :: _ =>
      -- A quadruple or a tuple, or one or more of all these between braces (X.680, 41.8).
      if first.item != .sign "{" || (numbersOf own).isSome then one own else List.flatten <$> (commas (inside own)).mapM one
    | [] => throw ⟨"41.8", "there is no string"⟩
  if let some code := list.find? (!hasCharacter name ·) then throw ⟨"41", s!"{name} has no character {code}"⟩
  return list

/-- Names in alphabetical order (X.680, C.3.2.2). -/
def byName {α : Type} (name : α → String) (all : List α) : List α :=
  all.mergeSort fun a b => decide (name a ≤ name b)

/-- What a type is without its tags and constraints for an implicit tag: a choice or an open type takes none. -/
def Kind.isBare : Kind → Bool
  | .choice _ | .open_ => true
  | _ => false

/-- The normal form of a type while it is made: what stands before its constraints and what behind them, which is the OF of a sequence or set of
something with its type (X.680, C.3.2.3 f, sentence 9). -/
structure Normal where
  head : List String
  constraints : List String := []
  tail : List String := []
  /-- Whether there is a class, an object or a set of objects in it, for which X.680 has no normal form (X.680, C.3.3). They stand here by what
  they are: the module and the name. -/
  hasObjects : Bool := false

def Normal.items (own : Normal) : List String := own.head ++ own.constraints ++ own.tail

/-- The item that says that a normal form has something of classes in it. -/
def objectsHere : String := "objects:"

/-- With commas between them. -/
def withCommas (all : List (List String)) : List String :=
  (all.map ("," :: ·)).flatten.drop 1

/-- The types of strings among which a value of one is one of the other (X.680, C.5): all of group A, and each of group B by itself. The types
that are defined by a tag before a type of strings are the same as that (X.680, C.4.2 with 46.3, 47.3 and 48.3). -/
def Kind.stringGroup? : Kind → Option String
  | .string name => some (if isUniversalString name then "UniversalString" else name)
  | .useful name => some (if name == "ObjectDescriptor" then "GraphicString" else "UniversalString")
  | _ => none

/-- Whether a value is one of this kind at all, before any constraint: its form; a name that an enumeration or a choice has, or what a newer version has added to it
(X.680, 7.2); all components that have to be there (X.680, 25.20 and 27.9); the characters of a type of strings; the form of a time (X.680, 46.3 and 47.3) and its settings
(X.680, 38.4); arcs that an identifier can have (X.680, 32.11) and labels (X.680, 34.3 and 35.3). What a name stands for is one of the type that takes it (X.680, C.6.1,
sentence 2). What is inside of it, and its constraints, are asked where all values are (`belongs`). -/
def Kind.takes (own : Kind) (value : Val) : Bool :=
  match own, value with
  | .boolean, .boolean _ | .integer _, .integer _ | .real, .real _ | .null, .null => true
  | .enumerated root more, .enumerated name => (root ++ more.getD []).any (·.1 == name)
  | .enumerated _ more, .unknown (.integer _) => more.isSome
  | .bitString _, .bits _ | .bitString _, .containing _ | .octetString, .octets _ | .octetString, .containing _ => true
  | .sequence members, .components all | .set members, .components all =>
    let (names, order) := ((all.map (·.1)).filter (· != "..."), members.all.map (·.name))
    -- What was added and has a default stands there also where nobody gave it (X.680, 25.12), so it doesn't ask for the others of its time: `belongs` knows its value.
    let isGiven (name : String) : Bool := !members.added.any fun one => one.name == name && one.presence matches .default _
    (names.length = all.length || members.more.isSome) && names.all order.contains && (twice names).isEmpty &&
      (!(own matches .sequence _) || names == order.filter names.contains) && (checkComponents members false (names.filter isGiven)).isOk
  | .sequenceOf .., .list _ | .setOf .., .bag _ => true
  | .choice members, .choice name _ => members.all.any (·.name == name)
  | .choice members, .unknown _ => members.more.isSome
  | .objectIdentifier, .arcs (first :: second :: _) => first = 2 || first < 2 && second < 40
  | .relativeOid, .arcs arcs => !arcs.isEmpty
  | .iri, .labels own | .relativeIri, .labels own => !own.isEmpty && own.all fun text => isIntegerLabel text || isOtherLabel text
  | .embeddedPdv, .components _ | .external, .components _ | .characterString, .components _ => true
  | .string name, .string codes => codes.all (hasCharacter name)
  | .useful name, .string codes =>
    if name == "ObjectDescriptor" then codes.all (hasCharacter "GraphicString")
    else (GeneralTime.read (name == "UTCTime") (codes.map Char.ofNat)).isSome
  | own, .time value => own.hasTime value
  | .open_, .open_ .. | .open_, .encoded _ => true
  | _, _ => false

/-- What a name of some items needs and can't be known, since a module that is not here has it: straight from there, or through what other names
stand for. -/
def missingIn (spec : Spec) : (fuel : Nat) → Scope → Written → Option Fault
  | 0, _, _ => none
  | fuel + 1, scope, own => own.findSome? fun token => match token.item with
    | .name name => match spec.find? scope ⟨none, name⟩ with
      | some (.assigned module found) => if found.parameters.isSome || found.meaning matches .type _ | .class _ then none
          else missingIn spec fuel (.mk module []) found.body
      | some (.parameter place written _) => missingIn spec fuel place written
      | none => let why := spec.unknown scope ⟨none, name⟩; if why.isMissing then some why else none
    | _ => none

/-- Whether a type is one of any type. -/
def Kind.isOpenKind : Kind → Bool
  | .open_ => true
  | _ => false

/-- Types that are TIME with some settings and another tag (X.680, 38.4). -/
def Kind.isTime : Kind → Bool
  | .time | .date | .timeOfDay | .dateTime | .duration => true
  | _ => false

/-- A number of REAL as the three numbers of its other type (X.680, C.3.2.5 e and C.3.2.6). -/
def Real.items : Real → List String
  | .plusInfinity => ["PLUS-INFINITY"]
  | .minusInfinity => ["MINUS-INFINITY"]
  | .notANumber => ["NOT-A-NUMBER"]
  | .plusZero => ["0"]
  | .minusZero => ["-", "0"]
  | .binary m e => ["{", "mantissa", toString m, ",", "base", "2", ",", "exponent", toString e, "}"]
  | .decimal m e => ["{", "mantissa", toString m, ",", "base", "10", ",", "exponent", toString e, "}"]

/-! ## Notation of XML -/


/-- The production of a type for Tables 4 and 5, whatever names, tags and constraints are around it (X.680, 26.8 and 26.10.1 to 26.10.3; X.681,
14.10). -/
def Kind.production : Kind → String
  | .boolean => "BooleanType"
  | .integer _ => "IntegerType"
  | .enumerated .. => "EnumeratedType"
  | .real => "RealType"
  | .bitString _ => "BitStringType"
  | .octetString => "OctetStringType"
  | .null => "NullType"
  | .sequence _ => "SequenceType"
  | .set _ => "SetType"
  | .sequenceOf .. => "SequenceOfType"
  | .setOf .. => "SetOfType"
  | .choice _ => "ChoiceType"
  | .objectIdentifier => "ObjectIdentifierType"
  | .relativeOid => "RelativeOIDType"
  | .iri => "IRIType"
  | .relativeIri => "RelativeIRIType"
  | .embeddedPdv => "EmbeddedPDVType"
  | .external => "ExternalType"
  | .characterString => "UnrestrictedCharacterStringType"
  | .time => "TimeType"
  | .date => "DateType"
  | .timeOfDay => "TimeOfDayType"
  | .dateTime => "DateTimeType"
  | .duration => "DurationType"
  | .string _ => "RestrictedCharacterStringType"
  | .useful _ => "UsefulType"
  | .open_ => "ObjectClassFieldType"

/-- Whether the values of a list of this type stand in tags of their own, by Table 5 (X.680, 26.5): `none` where it depends on how the value is
written (X.680, 26.6 and 26.7). Table 5 has no line for the types of time; what they are written as has no tags, so they get some. An open
type's do, too (X.681, 14.11). -/
def Kind.isDelimited? (own : Kind) : Option Bool :=
  match own with
  | .boolean | .enumerated .. => none
  | .string _ | .characterString => some (Gen.xmlLists.lookup "CharacterStringType" == some (some "XMLDelimitedItemList"))
  | own => some (Gen.xmlLists.lookup own.production != some (some "XMLValueList"))

/-- The type that a tag names (X.680, 14.2 and 16.2): a reference, with its module behind a point or not, or a built-in type. -/
def typeOfTag (tag : String) : Option Ty :=
  -- A name that begins with `XML` has a low line before it in a tag (X.680, 14.2, sentence 4).
  if "XML".toList.isPrefixOf tag.toList then none else
  let name := nameOfTag tag
  match name.splitOn "." with
  | [module, name] => some (.defined ⟨some (withoutWhite module), withoutWhite name⟩ none)
  | _ =>
    if usefulTypes.contains name then some (.useful name)
    else if Gen.stringTypes.any fun (one, other, _) => one == name || other == some name then some (.string name)
    else match (builtinTags.find? (·.2 == name)).map (·.1) with
      | some "BitStringType" => some (.bitString [])
      | some "BooleanType" => some .boolean
      | some "DateType" => some .date
      | some "DateTimeType" => some .dateTime
      | some "DurationType" => some .duration
      | some "IntegerType" => some (.integer [])
      | some "IRIType" => some .iri
      | some "NullType" => some .null
      | some "ObjectIdentifierType" => some .objectIdentifier
      | some "OctetStringType" => some .octetString
      | some "RealType" => some .real
      | some "RelativeIRIType" => some .relativeIri
      | some "RelativeOIDType" => some .relativeOid
      | some "TimeType" => some .time
      | some "TimeOfDayType" => some .timeOfDay
      | _ => if isTypeReference name then some (.defined ⟨none, name⟩ none) else none

/-- How words are written in a value: for each type of words whether as a tag or as characters. In one assignment it is always the same way (X.680,
18.4, 19.10, 20.9, 21.7 and 22.10). -/
abbrev Words := List (String × Bool)

/-- Whether no type has both ways. -/
def Words.isEven (own : Words) : Bool :=
  own.all fun (type, isTag) => !own.contains (type, !isTag)

/-- `XMLSignedNumber`: digits, with a minus right before them unless they are a zero (X.680, 19.9 and 19.13). -/
def xmlNumber? (text : String) : Option Int :=
  match text.toList with
  | '-' :: own => if isNumber (String.ofList own) && own != ['0'] then (decimal? (String.ofList own)).map fun n => -(n : Int) else none
  | _ => if isNumber text then (decimal? text).map fun n => (n : Int) else none

/-- The components of an object identifier in XML, with points between them, each a number, a name of X.660, or a name with its number (X.680, 32.3
and 33.3). -/
def xmlArcs? (isRelative : Bool) (text : String) : Option (List Nat) := do
  let parts ← (text.splitOn ".").mapM fun part =>
    match (part.splitOn "(") with
    | [one] => if isNumber one then some (⟨"", one, .number one⟩, none) else if isIdentifier one then some (⟨"", one, .name one⟩, none) else none
    | [name, number] =>
      let number := String.ofList number.toList.dropLast
      if isIdentifier name && isNumber number && part.toList.getLast? == some ')' then
        some ((⟨"", name, .name name⟩ : Token), some [(⟨"", number, .number number⟩ : Token)]) else none
    | _ => none
  arcsOf (fun _ _ => none) (if isRelative then [3] else []) parts

mutual
/-- Whether a set of whole numbers has a number in it (X.680, 50.2 and 51.2 to 51.4), as far as it is made of values, types, ranges and their arithmetic; none
where it has something else. -/
def numberIn (spec : Spec) (fuel : Nat) (scope : Scope) (own : Elements) (n : Int) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let number (written : Written) : Option Int := (intOf spec fuel scope [] written).toOption
    -- A type in the set has the numbers that its own constraints let through, which are its root (X.680, 51.3.2 and 51.3.3).
    let ofType (inner : Ty) : Option Bool := match form spec fuel scope inner with
      | .ok it => it.constraints.foldlM (init := true) fun before (place, .mk constraint _) => match constraint with
        | .subtype root _ => (numberIn spec fuel place root n).map (before && ·)
        | _ => none
      | .error _ => none
    match own with
    | .all => some true
    | .one written => match number written, readType written with
      | some m, _ => some (m == n)
      | none, some inner => ofType inner
      | none, none => none
    | .includes inner => ofType inner
    | .range low isLowOpen high isHighOpen => do
      let above ← match low with
        | none => some true
        | some written => (number written).map fun end_ => if isLowOpen then end_ < n else end_ ≤ n
      let below ← match high with
        | none => some true
        | some written => (number written).map fun end_ => if isHighOpen then n < end_ else n ≤ end_
      return above && below
    | .union a b => do return (← numberIn spec fuel scope a n) || (← numberIn spec fuel scope b n)
    | .intersection a b => do return (← numberIn spec fuel scope a n) && (← numberIn spec fuel scope b n)
    | .except a b => do return (← numberIn spec fuel scope a n) && !(← numberIn spec fuel scope b n)
    | _ => none

/-- Whether a type of REAL has only numbers of base 2: a constraint on its component `base` lets 2 through and not 10 (X.680, 21.8, sentence 3; G.2.4.2), whatever
names or arithmetic it is written with. -/
def Form.isBinaryOnly (spec : Spec) (type : Form) : Bool :=
  type.constraints.any fun (scope, .mk constraint _) => match constraint with
    | .subtype (.components _ all) _ => all.any fun (name, by_, _) => name == "base" && match by_ with
      | some (.mk (.subtype root _) _) => numberIn spec spec.fuel scope root 2 == some true && numberIn spec spec.fuel scope root 10 == some false
      | _ => false
    | _ => false

/-- The tag that a type has in a list or as an open type's: its name where it is a reference, whatever tags and constraints are around it, and
what Table 4 has for it else (X.680, 26.10; X.681, 14.10 to 14.12 and 15.6). -/
def tagNameOf (spec : Spec) (fuel : Nat) (scope : Scope) (own : Ty) : Result String := do
  match fuel with
  | 0 => circle
  | fuel + 1 => match own with
    | .tagged _ _ _ _ of | .instructed _ _ of | .constrained of _ => tagNameOf spec fuel scope of
    | .selection name of => match (← form spec fuel scope of).kind with
      | .choice own => match own.all.find? (·.name == name) with
        | some one => tagNameOf spec fuel one.scope one.type
        | none => throw ⟨"30.1", s!"`{name}` is no alternative"⟩
      | _ => throw ⟨"30.1", "this is no choice"⟩
    | .defined name none => match spec.find? scope name with
      | some (.parameter place written governor) => match governor, readType written with
        | some governor, none => match readType governor with
          | some type => tagNameOf spec fuel scope type
          | none => throw ⟨"X.683, 9.6", "this is no type"⟩
        | _, some type => tagNameOf spec fuel place type
        | none, none => throw ⟨"X.683, 9.6", "this is no type"⟩
      -- A type of another module has its own name alone (X.680, 26.10).
      | _ => return tagOfName name.name
    | .useful name | .string name => return name
    -- A field has the tag of the type that is written for it, in its class or in an object, with that type's name (X.681, 14.10, 14.12 and 15.6).
    | .field of arguments path =>
      let last := path.getLast?.getD ""
      match classNamed spec fuel scope of arguments with
      | .ok class_ => match ← fieldAt spec fuel class_ path with
        | (found, .value _ type _ _) | (found, .valueSet _ type _) => tagNameOf spec fuel found.scope type
        | _ => return "OPEN_TYPE"
      | .error _ =>
        let from_ ← linked spec fuel (← objectsNamed spec fuel scope (← writtenOf of arguments)) path.dropLast
        match from_.all.head?.bind (·.setting? last), (from_.all.head?.map (·.of)).or from_.of with
        | some (.type place type), _ => tagNameOf spec fuel place type
        | _, some class_ => match class_.field? last with
          | some (.value _ type _ _) | some (.valueSet _ type _) => tagNameOf spec fuel class_.scope type
          | _ => throw ⟨"X.681, 15.5", "this is no type"⟩
        | _, none => throw ⟨"X.681, 15.13", "there is no object"⟩
    | own =>
      let inner ← form spec fuel scope own
      match inner.kind with
      -- A field of one type has the tag of that type (X.681, 14.10), and one of any type has this one (X.681, 14.11).
      | .open_ => return "OPEN_TYPE"
      | .string name | .useful name => return name
      | kind => return (Gen.xmlTypeNames.lookup kind.production).join.getD ""

/-- A value of a type from what stands between its tags in XML (X.680, 16.4, 17.8, 17.10, and the clause of each type), with how its words are
written. A name in it is never a reference. -/
def xmlValueOf (spec : Spec) (fuel : Nat) (type : Form) (own : List Node) : Result (Val × Words) := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let bad {α : Type} (rule what : String) : Result α := throw ⟨rule, what⟩
    -- White space says nothing but in a string (X.680, 16.2, sentence 8, and 41.9, sentence 3).
    let solid := own.filter (!·.isBlank)
    let text? : Option String := if solid.any fun one => one matches .element .. then none
      else some (withoutWhite (String.join (own.map fun
        | .text own => own
        | _ => "")))
    let word? : Option String := match solid with
      | [one] => if one.isOneTag then some one.name else none
      | _ => none
    let typed? : Option (String × List Node) := match solid with
      | [one] => if one matches .element .. then some (one.name, one.inside) else none
      | _ => none
    -- The value that bits or octets are the encoding of, in the tags of its type (X.680, 22.11 and 23.4).
    let content? : Result (Option (Val × Words)) := match type.contents?, typed? with
      | some (place, some inner, none), some (tag, inside) => do
        if tag != (← tagNameOf spec fuel place inner) then bad "22.11" s!"`{tag}` is not the type of the contents"
        let (value, words) ← xmlValueOf spec fuel (← form spec fuel place inner) inside
        return some (.containing value, words)
      | _, _ => return none
    match type.kind with
    | .boolean => match word?, text? with
      | some "true", _ => return (.boolean true, [("BOOLEAN", true)])
      | some "false", _ => return (.boolean false, [("BOOLEAN", true)])
      | _, some "true" | _, some "1" => return (.boolean true, [("BOOLEAN", false)])
      | _, some "false" | _, some "0" => return (.boolean false, [("BOOLEAN", false)])
      | _, _ => bad "18.3" "this is no value of BOOLEAN"
    | .integer named => match word?, text? with
      | some name, _ => match named.lookup name with
        | some n => return (.integer n, [("INTEGER", true)])
        | none => bad "19.11" s!"`{name}` is no name of a number"
      | _, some text => match xmlNumber? text, named.lookup text with
        | some n, _ => return (.integer n, [])
        | none, some n => return (.integer n, [("INTEGER", false)])
        | none, none => bad "19.9" "this is no whole number"
      | _, _ => bad "19.9" "this is no whole number"
    | .enumerated root more =>
      let (name, isTag) := match word?, text? with
        | some name, _ => (name, true)
        | _, some name => (name, false)
        | _, _ => ("", false)
      if ((root ++ more.getD []).lookup name).isSome then return (.enumerated name, [("ENUMERATED", isTag)])
      else bad "20.10" s!"`{name}` is no value"
    | .real => match word?, text? with
      | some "PLUS-INFINITY", _ => return (.real .plusInfinity, [("REAL", true)])
      | some "MINUS-INFINITY", _ => return (.real .minusInfinity, [("REAL", true)])
      | some "NOT-A-NUMBER", _ => return (.real .notANumber, [("REAL", true)])
      | _, some "INF" => return (.real .plusInfinity, [("REAL", false)])
      | _, some "-INF" => return (.real .minusInfinity, [("REAL", false)])
      | _, some "NaN" => return (.real .notANumber, [("REAL", false)])
      | _, some text =>
        let (isNegative, digits) := match text.toList with
          | '-' :: digits => (true, digits)
          | digits => (false, digits)
        if digits.isEmpty || (numberLength digits).1 != digits.length || !isReal (String.ofList digits) then bad "21.6" "this is no number"
        let number := Real.ofDigits (String.ofList digits)
        let number := if isNegative then number.negated else number
        if type.isBinaryOnly spec then match number.asBinary? with
          | some number => return (.real number, [])
          | none => bad "21.8" "the exponent is too large here for a number of base 2"
        return (.real number, [])
      | _, _ => bad "21.6" "this is no number"
    | .bitString named =>
      if let some found ← content? then return found
      match text? with
      -- Nothing at all is no bits (X.680, 22.14).
      | some text =>
        if text.toList.all fun c => c == '0' || c == '1' || isWhite c then return (.bits (type.kind.bitsOf (bitsOfBinary text)), [])
        let names := (String.ofList (text.toList.map fun c => if isWhite c then ' ' else c)).splitOn " " |>.filter (· != "")
        match bitsNamed named names with
        | some bits => return (.bits (withoutZeros bits), [("BIT STRING", false)])
        | none => bad "22.13" "a name is no name of a bit"
      | none =>
        if solid.any fun one => !one.isOneTag then bad "22.9" "these are no bits"
        match bitsNamed named (solid.map Node.name) with
        | some bits => return (.bits (withoutZeros bits), [("BIT STRING", true)])
        | none => bad "22.13" "a name is no name of a bit"
    | .octetString =>
      if let some found ← content? then return found
      match text? with
      | some text =>
        let digits := digitsOf text
        if digits.any fun c => (halfOctet? c).isNone then bad "23.3" "these are no octets"
        if digits.length % 2 != 0 then bad "23.8" "an octet has only one digit"
        return (.octets (octetsOfBits (bitsOfHex text)), [])
      | none => bad "23.3" "these are no octets"
    | .null => if solid.isEmpty then return (.null, []) else bad "24.3" "something stands in NULL"
    | .sequence members | .set members =>
      if solid.any fun one => !(one matches .element ..) then bad "25.18" "something stands between the components"
      let names := solid.map Node.name
      checkComponents members (type.kind matches .sequence _) names
      let all ← members.all.filterMapM fun one => do
        match solid.find? (·.name == one.name), one.presence with
        | some node, _ => do
          let (value, words) ← xmlValueOf spec fuel (← componentForm spec fuel one) node.inside
          return some ((one.name, value), words)
        | none, .default written => return some ((one.name, ← valueOf spec fuel one.scope (← componentForm spec fuel one) written), [])
        | none, _ => return none
      return (.components (all.map (·.1)), all.flatMap (·.2))
    | .sequenceOf name place of | .setOf name place of =>
      let isSet := type.kind matches .setOf ..
      if solid.isEmpty then return (if isSet then .bag [] else .list [], [])
      if solid.any fun one => !(one matches .element ..) then bad "26.3" "something stands between the values"
      let inner ← form spec fuel place of
      let tag ← tagNameOf spec fuel place of
      -- (X.680, 26.9)
      let delimiter := name.getD tag
      let isWords : Bool := match inner.kind with
        | .boolean => solid.all fun one => one.isOneTag && ["true", "false"].contains one.name
        | .enumerated root more => solid.all fun one => one.isOneTag && ((root ++ more.getD []).lookup one.name).isSome
        | _ => false
      let isDelimited := inner.kind.isDelimited?.getD !isWords
      let all ← solid.mapM fun one => do
        if isDelimited then
          if one.name != delimiter then bad "26.10" s!"`{one.name}` is not `{delimiter}`"
          let (value, words) ← xmlValueOf spec fuel inner one.inside
          -- Words as tags have none around them (X.680, 26.6 and 26.7).
          if inner.kind.isDelimited?.isNone && words.any (·.2) then bad "26.6" "a word as a tag stands in another tag"
          return (value, words)
        -- A value that is written as nothing stands there as the tag of its type (X.680, 26.4).
        else if one.isOneTag && one.name == tag && !isWords then xmlValueOf spec fuel inner []
        else xmlValueOf spec fuel inner [one]
      return (if isSet then .bag (all.map (·.1)) else .list (all.map (·.1)), all.flatMap (·.2))
    | .choice members => match typed? with
      | some (name, inside) => match members.all.find? (·.name == name) with
        | some one => do
          let (value, words) ← xmlValueOf spec fuel (← componentForm spec fuel one) inside
          return (.choice name value, words)
        | none => bad "29.12" s!"`{name}` is no alternative"
      | none => bad "29.11" "there is no alternative"
    | .objectIdentifier | .relativeOid => match text?.bind (xmlArcs? (type.kind matches .relativeOid)) with
      | some arcs => return (.arcs arcs, [])
      | none => bad "32.3" "this is no object identifier"
    | .iri | .relativeIri =>
      let isRelative := type.kind matches .relativeIri
      match text? with
      | some text =>
        if !isIri isRelative text then bad (if isRelative then "35.3" else "34.3") "this is no resource identifier"
        return (.labels ((labels text).filterMap fun token => if token.item == .sign "/" then none else some token.text), [])
      | none => bad "34.3" "this is no resource identifier"
    | .embeddedPdv | .external | .characterString => match type.kind.associated? with
      | some (place, inner) => xmlValueOf spec fuel (← form spec fuel place inner) own
      | none => bad "36.4" "the type has no other one"
    | .time | .date | .timeOfDay | .dateTime | .duration => match text?.bind Time.read with
      | some own => if type.kind.hasTime own then return (.time own, []) else bad "38.4.5" "this is no value of the type"
      | none => bad "38.3.2" "this is no time"
    | .string name => match (writtenOfNodes own).bind (xmlcstring? true) with
      | some codes => match codes.find? (!hasCharacter name ·) with
        | some code => bad "41" s!"{name} has no character {code}"
        | none => return (.string codes, [])
      | none => bad "12.15" "this is no string"
    | .useful name => match (writtenOfNodes own).bind (xmlcstring? true) with
      | some codes =>
        if name == "GeneralizedTime" && (GeneralTime.read false (codes.map Char.ofNat)).isNone then bad "46.3" "this is no GeneralizedTime"
        if name == "UTCTime" && (GeneralTime.read true (codes.map Char.ofNat)).isNone then bad "47.3" "this is no UTCTime"
        return (.string codes, [])
      | none => bad "12.15" "this is no string"
    -- In a module there are the tags of the value's type, and never its encoding in half octets (X.681, 14.9, 14.9.1 and 14.9.2).
    | .open_ => match typed? with
      | some (tag, inside) =>
        let place := type.field.1
        match typeOfTag tag with
        | some inner => do
          let (value, words) ← xmlValueOf spec fuel (← form spec fuel place inner) inside
          return (.open_ place inner value, words)
        | none => bad "14.3" s!"`{tag}` names no type"
      | none => bad "X.681, 14.9.1" "there is no tag with a type"

/-- The type and the value of an assignment in XML (X.680, 16.2): the tag names the type, and an empty one stands only for a value that is written
as nothing (X.680, 16.5). -/
def xmlAssigned (spec : Spec) (fuel : Nat) (scope : Scope) (text : String) : Result (Form × Val) := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    match (nodesOf text).map (·.filter (!·.isBlank)) with
    | some [one] =>
      let some type := typeOfTag one.name | throw ⟨"14.3", s!"`{one.name}` names no type"⟩
      let type ← form spec fuel scope type
      let (value, words) ← xmlValueOf spec fuel { type with field := (scope, type.field.2) } one.inside
      if !words.isEven then throw ⟨"18.4", "words are written in both ways"⟩
      return (type, value)
    | _ => throw ⟨"16.2", "this is no value in XML"⟩

/-- A value of a type from its items (X.680, 17.7 to 17.13). -/
def valueOf (spec : Spec) (fuel : Nat) (scope : Scope) (type : Form) (own : Written) : Result Val := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let isBrace := own.head?.any (·.item == .sign "{")
    -- A name that is none of the type's own is a reference (X.680, 17.11, 19.12 and 20.11), and so is what an object has (X.681, 15).
    if let first :: more := own then
      if let .name text := first.item then
        let isWord := isReserved text
        let isChoice := (type.kind matches .choice _) && more.head?.any (·.item == .sign ":")
        let isOpen := (type.kind matches .open_) && own.any (·.item == .sign ":")
        if !isWord && !isChoice && !isOpen && !type.kind.hasName text then return ← valueOfReference spec fuel scope type own
    let bad {α : Type} (rule what : String) : Result α := throw ⟨rule, what⟩
    let name? : Option String := match own with
      | [token] => match token.item with
        | .name text => some text
        | _ => none
      | _ => none
    match type.kind with
    | .boolean => match name? with
      | some "TRUE" => return .boolean true
      | some "FALSE" => return .boolean false
      | _ => bad "18.3" "this is neither TRUE nor FALSE"
    | .integer named => return .integer (← intOf spec fuel scope named own)
    | .enumerated root more => match name? with
      | some name => if ((root ++ more.getD []).lookup name).isSome then return .enumerated name else bad "20.10" s!"`{name}` is no value"
      | none => bad "20.8" "this is no name"
    | .real => return .real (← realOf spec fuel scope type own)
    | .null => if name? == some "NULL" then return .null else bad "24.3" "this is not NULL"
    | .bitString named =>
      if own.head?.any (·.item == .name "CONTAINING") then return ← containingOf spec fuel type (own.drop 1)
      if (type.contents?.any fun (_, type, by_) => type.isSome && by_.isNone) then bad "22.20" "only CONTAINING is for this type"
      match own with
      | [token] => match token.item with
        -- With names for bits, zeros at the end are no part of the value (X.680, 22.7 and 22.18, sentence 7).
        | .bits text => return .bits (type.kind.bitsOf (bitsOfBinary text))
        | .hex text => return .bits (type.kind.bitsOf (bitsOfHex text))
        | _ => bad "22.9" "these are no bits"
      | _ =>
        if !isBrace then bad "22.9" "these are no bits"
        let names := (commas (inside own)).filterMap fun
          | [token] => match token.item with
            | .name text => some text
            | _ => none
          | _ => none
        if names.length != (commas (inside own)).length then bad "22.9" "these are no names"
        match bitsNamed named names with
        | some bits => return .bits (withoutZeros bits)
        | none => bad "22.13" "a name is no name of a bit"
    | .octetString =>
      if own.head?.any (·.item == .name "CONTAINING") then return ← containingOf spec fuel type (own.drop 1)
      if (type.contents?.any fun (_, type, by_) => type.isSome && by_.isNone) then bad "23.10" "only CONTAINING is for this type"
      match own with
      | [token] => match token.item with
        | .bits text => return .octets (octetsOfBits (bitsOfBinary text))
        -- With an odd number of digits a zero is behind the last one (X.680, 23.8).
        | .hex text => return .octets (octetsOfBits (bitsOfHex text))
        | _ => bad "23.3" "these are no octets"
      | _ => bad "23.3" "these are no octets"
    | .sequence own_ | .set own_ =>
      if !isBrace then bad "25.18" "the components are not between braces"
      let isOrdered := type.kind matches .sequence _
      let all ← (commas (inside own)).mapM fun one => match namedValue? one with
        | some found => pure found
        | none => bad "17.13" "a component has no name"
      componentsOf spec fuel scope own_ isOrdered all
    | .sequenceOf name place of | .setOf name place of =>
      if !isBrace then bad "26.3" "the values are not between braces"
      let inner ← form spec fuel place of
      let all ← (commas (inside own)).mapM fun one => match name with
        | none => valueOf spec fuel scope inner one
        -- (X.680, 26.12 and 28.5)
        | some name => match namedValue? one with
          | some (other, one) => if other == name then valueOf spec fuel scope inner one else bad "26.12" s!"`{other}` is not `{name}`"
          | none => bad "26.12" "a value has no name"
      return if type.kind matches .setOf .. then .bag all else .list all
    | .choice members => match own with
      | first :: colon :: more => match first.item with
        | .name name =>
          if colon.item != .sign ":" then bad "29.11" "there is no colon"
          match members.all.find? (·.name == name) with
          | some one => return .choice name (← valueOf spec fuel scope (← componentForm spec fuel one) more)
          | none => bad "29.12" s!"`{name}` is no alternative"
        | _ => bad "29.11" "there is no name"
      | _ => bad "29.11" "there is no alternative"
    | .objectIdentifier | .relativeOid =>
      if !isBrace then bad "32.3" "the components are not between braces"
      let arcs ← arcsIn spec fuel scope (type.kind matches .relativeOid) (inside own)
      -- Two arcs at least, three below the root, and 40 below each of its first two (X.680, 32.11 and its note; X.660, A.2 and A.3).
      if type.kind matches .objectIdentifier then
        match arcs with
        | first :: second :: _ => if 2 < first || first < 2 && 39 < second then bad "32.11" "an arc is none that X.660 has"
        | _ => bad "32.11" "an object identifier has two arcs at least"
      return .arcs arcs
    | .iri | .relativeIri => match own with
      | [token] => match token.item with
        | .quoted text =>
          let isRelative := type.kind matches .relativeIri
          if !isIri isRelative text then bad (if isRelative then "35.3" else "34.3") "this is no resource identifier"
          return .labels ((labels text).filterMap fun token => if token.item == .sign "/" then none else some token.text)
        | _ => bad "34.3" "this is no string"
      | _ => bad "34.3" "this is no string"
    | .embeddedPdv | .external | .characterString => match type.kind.associated? with
      | some (place, inner) =>
        let inner ← form spec fuel place inner
        valueOf spec fuel scope { inner with constraints := inner.constraints ++ type.constraints } own
      | none => bad "36.4" "the type has no other one"
    | .time | .date | .timeOfDay | .dateTime | .duration => match own with
      | [token] => match token.item with
        | .quoted text => match Time.read text with
          | some own => if type.kind.hasTime own then return .time own else bad "38.4.5" "this is no value of the type"
          | none => bad "38.3.2" "this is no time"
        | _ => bad "38.3.2" "this is no string"
      | _ => bad "38.3.2" "this is no string"
    | .string name => return .string (← charactersOf name (fun own => do
        match ← valueOfReference spec fuel scope type own with
        | .string own => return own
        | _ => bad "41.11" "this is no string") own)
    | .useful name =>
      let of := if name == "ObjectDescriptor" then "GraphicString" else "VisibleString"
      match ← charactersOf of (fun _ => bad "41.11" "this is no string") own with
      | text =>
        if name == "GeneralizedTime" && (GeneralTime.read false (text.map Char.ofNat)).isNone then bad "46.3" "this is no GeneralizedTime"
        if name == "UTCTime" && (GeneralTime.read true (text.map Char.ofNat)).isNone then bad "47.3" "this is no UTCTime"
        return .string text
    -- The type of the value stands before it (X.681, 14.8).
    | .open_ =>
      let some n := (table.lengths "Type" own).find? fun n => (own[n]?).any (·.item == .sign ":") | bad "X.681, 14.8" "there is no type"
      let some inner := readType (own.take n) | bad "X.681, 14.8" "there is no type"
      return .open_ scope inner (← valueOf spec fuel scope (← form spec fuel scope inner) (own.drop (n + 1)))

/-- A value behind CONTAINING, of the type that the bits or octets contain (X.680, 22.19 and 23.9). -/
def containingOf (spec : Spec) (fuel : Nat) (type : Form) (own : Written) : Result Val := do
  match fuel with
  | 0 => circle
  | fuel + 1 => match type.contents? with
    | some (scope, some inner, _) => return .containing (← valueOf spec fuel scope (← form spec fuel scope inner) own)
    | _ => throw ⟨"22.19", "CONTAINING is not for this type"⟩

/-- The values of components, those of a default too where they are left out (X.680, 25.12). -/
def componentsOf (spec : Spec) (fuel : Nat) (scope : Scope) (members : Members) (isOrdered : Bool) (own : List (String × Written)) :
    Result Val := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    checkComponents members isOrdered (own.map (·.1))
    let all ← members.all.filterMapM fun one => do
      match own.lookup one.name, one.presence with
      | some written, _ => return some (one.name, ← valueOf spec fuel scope (← componentForm spec fuel one) written)
      | none, .default written => return some (one.name, ← valueOf spec fuel one.scope (← componentForm spec fuel one) written)
      | none, _ => return none
    return .components all

/-- A number of REAL (X.680, 21.6 and 21.8): the special names, a decimal number, or the three numbers, of which the mantissa is not zero (see X.680,
21.6, sentence 6). -/
def realOf (spec : Spec) (fuel : Nat) (scope : Scope) (type : Form) (own : Written) : Result Real := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let digits (token : Token) : Option Real := match token.item with
      | .number text | .real text => if isReal text then some (.ofDigits text) else none
      | _ => none
    -- Where only base 2 is there, a decimal number is the one of base 2 with the same size (X.680, 21.8, sentence 3).
    let isBinary := type.isBinaryOnly spec
    let place (own : Real) : Result Real := if !isBinary then .ok own else match own.asBinary? with
      | some own => .ok own
      | none => .error ⟨"21.8", "the exponent is too large here for a number of base 2"⟩
    match own with
    | [token] => match token.item with
      | .name "PLUS-INFINITY" => return .plusInfinity
      | .name "MINUS-INFINITY" => return .minusInfinity
      | .name "NOT-A-NUMBER" => return .notANumber
      | _ => match digits token with
        | some own => place own
        | none => throw ⟨"21.6", "this is no number"⟩
    | [sign, token] => match digits token with
      | some own => if sign.item == .sign "-" then place own.negated else throw ⟨"21.6", "this is no number"⟩
      | none => throw ⟨"21.6", "this is no number"⟩
    | _ =>
      -- The three components of the type of 21.5, in their order and no other (X.680, 21.4 and 21.5).
      if ((commas (inside own)).map fun one => (namedValue? one).map (·.1)) != [some "mantissa", some "base", some "exponent"] then
        throw ⟨"21.5", "these are not the mantissa, the base and the exponent"⟩
      let part (name : String) : Result Int := match (commas (inside own)).findSome? fun one =>
        (namedValue? one).bind fun (other, one) => if other == name then some one else none with
        | some written => intOf spec fuel scope [] written
        | none => throw ⟨"21.5", s!"`{name}` is not there"⟩
      let (mantissa, base, exponent) := (← part "mantissa", ← part "base", ← part "exponent")
      if base != 2 && base != 10 then throw ⟨"21.5", "the base is neither 2 nor 10"⟩
      if mantissa = 0 then throw ⟨"21.6", "the mantissa is zero"⟩
      return .of (base = 2) mantissa exponent

/-- The arcs that the components of an object identifier say, or of a relative one (X.680, 32.3 to 32.13 and 33.3 to 33.6). A value of an object
identifier stands only at the beginning, and one of a relative one behind two arcs at least (X.680, 32.5 and 32.6). -/
def arcsIn (spec : Spec) (fuel : Nat) (scope : Scope) (isRelative : Bool) (own : Written) : Result (List Nat) := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let value? (before : Nat) (name : String) : Option (List Nat) :=
      let token : Token := ⟨"", name, .name name⟩
      match intOfReference spec fuel scope [token] with
      | .ok n => if 0 ≤ n then some [n.toNat] else none
      | .error _ => match spec.find? scope ⟨none, name⟩ with
        | some (.parameter place written _) => (arcsIn spec fuel place isRelative (inside written)).toOption
        | some (.assigned module found) => match found.meaning with
          | .value type written => match form spec fuel (.mk module []) type with
            | .ok inner =>
              let isOwn := if isRelative then inner.kind matches .relativeOid
                else if before = 0 then inner.kind matches .objectIdentifier else 2 ≤ before && inner.kind matches .relativeOid
              if isOwn then match written with
                | [_] => match valueOf spec fuel (.mk module []) inner written with
                  | .ok (.arcs own) => some own
                  | _ => none
                | _ => (arcsIn spec fuel (.mk module []) (inner.kind matches .relativeOid) (inside written)).toOption
              else none
            | .error _ => none
          | _ => none
        | none => none
    -- In a relative one names count for nothing without their numbers, for its first node is not known (X.680, 33.6).
    match arcsOf value? (if isRelative then [3] else []) (oidParts own) with
    | some all => return all
    | none => throw ((missingIn spec spec.fuel scope (own.filter fun token => (arcNames.all (·.2.1 != token.text)))).getD ⟨"32.7", "a component has no number"⟩)

/-- A value that a reference names, or that an object has, of a type that has the same values (X.680, 14.9 and C.6.1). -/
def valueOfReference (spec : Spec) (fuel : Nat) (scope : Scope) (type : Form) (own : Written) : Result Val := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let taken (value : Val) : Result Val :=
      if type.kind.takes value then .ok value else .error ⟨"C.6.1", "the value of this name is none of the type here"⟩
    match splitFields own with
    | (own, []) =>
      let (name, arguments) := referenceOf own
      match spec.find? scope name with
      -- What a parameter is given is a value of the type that governs it (X.683, 8.3, sentence 11, and 9.7), and that one has values here (X.683, 8.12;
      -- X.680, C.6.3).
      | some (.parameter place written governor) => match governor.bind readType with
        | some governor =>
          let inner ← form spec fuel scope governor
          let value ← valueOf spec fuel place inner written
          if ← haveMappings spec fuel inner type then return ← taken value
          else throw ⟨"14.9", s!"`{name.name}` is of another type"⟩
        | none => valueOf spec fuel place type written
      | some (.assigned module found) =>
        let some inside := bind? scope module found arguments | throw ⟨"X.683, 9.6", s!"`{name.name}` has other parameters"⟩
        match found.meaning with
        | .value other written =>
          let inner ← form spec fuel inside other
          let value ← valueOf spec fuel inside inner written
          -- The notation of 1988 has a reference to a value of any type for ANY.
          if type.base.2 matches .any _ then return .open_ inside other value
          if ← haveMappings spec fuel inner type then return ← taken value
          else throw ⟨"14.9", s!"`{name.name}` is of another type"⟩
        | .xmlValue text =>
          let (inner, value) ← xmlAssigned spec fuel inside text
          if ← haveMappings spec fuel inner type then return ← taken value
          else throw ⟨"14.9", s!"`{name.name}` is of another type"⟩
        | _ => throw ⟨"14.9", s!"`{name.name}` is no value"⟩
      -- The names of characters are those of a module, which is imported as any other (X.680, 42, sentence 5).
      | none => throw (spec.unknown scope name)
    | (own, path) => match ← settingOf spec fuel scope own path with
      | .written place written => valueOf spec fuel place type written
      | .type .. => throw ⟨"X.681, 15.5", "this is a type"⟩
/-- Whether values of one type are values of another one, too (X.680, C.4 and C.5): tags and constraints around a type make no difference
(X.680, C.4.2 and C.4.3), nor do the names of numbers and bits (X.680, C.4.5 and C.4.6); strings are the same in group A (X.680, C.5.1 to
C.5.8); and any types are when their normal forms are the same (X.680, C.4.1). It goes both ways and from one to the next (X.680, C.2.2),
and each value has one other at most (X.680, C.2.3): itself, as it is written here. -/
def haveMappings (spec : Spec) (fuel : Nat) (a b : Form) : Result Bool := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    match a.kind, b.kind with
    | .integer _, .integer _ | .bitString _, .bitString _ => return true
    | x, y =>
      if x.isTime && y.isTime then return true
      match x.stringGroup?, y.stringGroup? with
      | some x, some y => return x == y
      | _, _ =>
        match normal spec fuel [] a.base.1 a.base.2, normal spec fuel [] b.base.1 b.base.2 with
        | .ok x, .ok y => return x.items == y.items && (spec.areObjectsAlike || !x.items.contains objectsHere)
        | _, _ => return false

/-- The normal form of a type: its items without comments, after all that X.680, C.3.2.1 to C.3.2.6 does to them. Two types are identical
definitions when these are the same (X.680, 3.8.46, C.3.1 to C.3.3). One with a class, an object or a set of objects in it has the item
`objectsHere` (X.680, C.3.3). `seen` are the names that are being replaced: one of them in its own definition is an item of its own (X.680,
C.3.2.3 f, sentence 8). -/
def normal (spec : Spec) (fuel : Nat) (seen : List String) (scope : Scope) (own : Ty) : Result Normal := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let sub (own : Ty) : Result (List String) := Normal.items <$> normal spec fuel seen scope own
    let numbers (named : List (String × Written)) : Result (List String) := do
      let named ← named.mapM fun (name, number) => do return (name, ← intOf spec fuel scope [] number)
      return if named.isEmpty then [] else
        ["{"] ++ withCommas ((byName (·.1) named).map fun (name, n) => [name, "(", toString n, ")"]) ++ ["}"]
    let bad {α : Type} : Result α := throw ⟨"C.3.3", "a type with a class or objects has no normal form"⟩
    let components (first : List Component) (more : Option (List Addition)) (exception : Option Written) : Result (List String) := do
      let one (own : Component) : Result (List String) := do
        let inner ← normal spec fuel seen own.scope own.type
        -- A tag of automatic tagging is implicit but on a choice and an open type (X.680, 25.8 and 31.2.7 c).
        let isBare : Bool := (form spec fuel own.scope own.type).toOption.any fun it => it.kind.isBare
        let tag := match own.automatic with
          | some n => ["[", toString n, "]"] ++ if isBare then [] else ["IMPLICIT"]
          | none => []
        let presence ← match own.presence with
          | .required => pure []
          | .optional => pure ["OPTIONAL"]
          | .default value => do pure ("DEFAULT" :: (← normalValue spec fuel own.scope (← form spec fuel own.scope own.type) value))
        return own.name :: tag ++ inner.items ++ presence
      let root ← first.mapM one
      let behind ← (more.getD []).mapM fun
        | .one own => one own
        | .group version all => do
          return ["[["] ++ (version.map fun n => [toString n, ":"]).getD [] ++ withCommas (← all.mapM one) ++ ["]]"]
      let marker := if more.isSome then [["..."] ++ (exception.map fun own => "!" :: own.map (·.text)).getD []] else []
      return ["{"] ++ withCommas (root ++ marker ++ behind) ++ ["}"]
    match own with
    | .boolean => return { head := ["BOOLEAN"] }
    | .integer named => return { head := "INTEGER" :: (← numbers named) }
    | .bitString named => return { head := "BIT" :: "STRING" :: (← numbers named) }
    -- Its values have their numbers, and those of the root are in alphabetical order (X.680, C.3.2.2 c).
    | .enumerated .. => match (← form spec fuel scope own).kind with
      | .enumerated root more =>
        let write (all : List (String × Int)) := all.map fun (name, n) => [name, "(", toString n, ")"]
        return { head := ["ENUMERATED", "{"] ++ withCommas (write (byName (·.1) root) ++ (more.map fun more => ["..."] :: write more).getD []) ++ ["}"] }
      | _ => bad
    | .real => return { head := ["REAL"] }
    | .octetString => return { head := ["OCTET", "STRING"] }
    | .null => return { head := ["NULL"] }
    -- What can be added stands at the end (X.680, C.3.2.2 g); a set's components are in alphabetical order once they have their tags (X.680,
    -- C.3.2.4), and a choice's before they get them (X.680, C.3.2.2 h, sentence 17, and C.3.2.3 d).
    | .sequence lists | .set lists | .choice lists =>
      let .mk _ _ _ exception := lists
      match (← form spec fuel scope own).kind with
      | .sequence own => return { head := "SEQUENCE" :: (← components own.root own.more exception) }
      | .set own => return { head := "SET" :: (← components (byName (·.name) own.root) own.more exception) }
      | .choice own =>
        let root := (byName (·.name) own.root).zipIdx.map fun (one, i) => { one with automatic := one.automatic.map fun _ => i }
        return { head := "CHOICE" :: (← components root own.more exception) }
      | _ => bad
    | .sequenceOf name of => return { head := ["SEQUENCE"], tail := "OF" :: (name.map ([·])).getD [] ++ (← sub of) }
    | .setOf name of => return { head := ["SET"], tail := "OF" :: (name.map ([·])).getD [] ++ (← sub of) }
    -- The alternative that is named takes its place (X.680, C.3.2.3 e).
    | .selection name of => match (← form spec fuel scope of).kind with
      | .choice own => match own.all.find? (·.name == name) with
        | some one =>
          let inner ← normal spec fuel seen one.scope one.type
          return { inner with head := (one.automatic.map fun n => ["[", toString n, "]"]).getD [] ++ inner.head }
        | none => bad
      | _ => bad
    -- IMPLICIT is written where the module's tags are implicit, but not before a choice or an open type (X.680, C.3.2.2 g and h).
    | .tagged _ tagClass number how of =>
      let inner ← normal spec fuel seen scope of
      let isBare := match (← form spec fuel scope of).kind with
        | .choice _ | .open_ => true
        | _ => false
      let word := match how with
        | some .implicit => ["IMPLICIT"]
        | some .explicit => ["EXPLICIT"]
        | none => if scope.module.tags == .implicit && !isBare then ["IMPLICIT"] else []
      let tagClass := match tagClass with
        | some .universal => ["UNIVERSAL"]
        | some .application => ["APPLICATION"]
        | some .private => ["PRIVATE"]
        | _ => []
      return { head := ["["] ++ tagClass ++ [toString (← intOf spec fuel scope [] number), "]"] ++ word ++ inner.items }
    | .instructed reference instruction of =>
      return { head := ["[", reference.getD scope.module.encoding, ":"] ++ instruction.map (·.text) ++ ["]"] ++ (← sub of) }
    | .constrained of by_ =>
      let inner ← normal spec fuel seen scope of
      return { inner with constraints := inner.constraints ++ (← normalConstraint spec fuel scope (← form spec fuel scope of) by_) }
    | .string name => match Gen.stringTypes.find? fun (one, other, _) => one == name || other == some name with
      | some (one, _) => return { head := [one] }
      | none => bad
    -- ObjectDescriptor is a reference to its definition in items (X.680, 45.1 and 48.3; C.3.2.3 f); those of the two times go on in words (X.680, 46.3 and 47.3), which
    -- no list of items has, so they keep their names.
    | .useful name => return { head := if name == "ObjectDescriptor" then (Gen.objectDescriptor.drop 2).map Item.written else [name] }
    | .objectIdentifier => return { head := ["OBJECT", "IDENTIFIER"] }
    | .relativeOid => return { head := ["RELATIVE-OID"] }
    | .iri => return { head := ["OID-IRI"] }
    | .relativeIri => return { head := ["RELATIVE-OID-IRI"] }
    | .embeddedPdv => return { head := ["EMBEDDED", "PDV"] }
    | .external => return { head := ["EXTERNAL"] }
    | .characterString => return { head := ["CHARACTER", "STRING"] }
    | .time => return { head := ["TIME"] }
    | .date => return { head := ["DATE"] }
    | .timeOfDay => return { head := ["TIME-OF-DAY"] }
    | .dateTime => return { head := ["DATE-TIME"] }
    | .duration => return { head := ["DURATION"] }
    | .any definedBy => return { head := "ANY" :: (definedBy.map fun name => ["DEFINED", "BY", name]).getD [] }
    -- A name gives way to what it stands for, with what its parameters are given (X.680, C.3.2.3 f), and a set of values to its type with
    -- that set as a constraint (X.680, C.3.2.2 a).
    | .defined name arguments => match spec.find? scope name with
      | some (.parameter place written governor) => match governor.bind readType, readValueSet written with
        | some type, some (root, more) =>
          let inner ← normal spec fuel seen scope type
          let by_ : Constraint := .mk (.subtype root more) none
          return { inner with constraints := inner.constraints ++ (← normalConstraint spec fuel place (← form spec fuel scope type) by_) }
        | _, _ => match readType written with
          | some type => normal spec fuel seen place type
          | none => bad
      | some (.assigned module found) =>
        let some inside := bind? scope module found arguments | bad
        let key := s!"{module.name}.{found.name}{((arguments.getD []).map write)}"
        -- One special item, the same in each type (X.680, C.3.2.3 f, sentence 8).
        if seen.contains key then return { head := ["itself:"] }
        match found.meaning with
        | .type own => normal spec fuel (key :: seen) inside own
        | .valueSet type root more =>
          let inner ← normal spec fuel (key :: seen) inside type
          let by_ : Constraint := .mk (.subtype root more) none
          return { inner with constraints := inner.constraints ++ (← normalConstraint spec fuel inside (← form spec fuel inside type) by_) }
        | _ => bad
      | none => bad
    | .field of arguments path =>
      return { head := [objectsHere] ++ namesHere spec spec.fuel scope (← writtenOf of arguments) ++ path.map ("&" ++ ·) }
    | .instanceOf of => return { head := ["INSTANCE", "OF", objectsHere] ++ namesHere spec spec.fuel scope (← writtenOf of none) }

/-- A constraint in a normal form, with the type that it is on. -/
def normalConstraint (spec : Spec) (fuel : Nat) (scope : Scope) (parent : Form) (own : Constraint) : Result (List String) := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let .mk constraint exception := own
    let inner ← match constraint with
      | .subtype root more =>
        let root ← normalElements spec fuel scope parent root
        pure (root ++ match more with
          | none => []
          | some _ => [",", "..."]) >>= fun own => match more with
          | some (some more) => do pure (own ++ [","] ++ (← normalElements spec fuel scope parent more))
          | _ => pure own
      | .user all => pure (["CONSTRAINED", "BY", "{"] ++ withCommas (all.map fun (governor, own) =>
          (governor.map fun own => own.map (·.text) ++ [":"]).getD [] ++ own.map (·.text)) ++ ["}"])
      | .relation set at_ => pure ([objectsHere] ++ namesHere spec spec.fuel scope set ++ at_.map fun (level, names) => s!"@{level} {names}")
      | .contents type by_ => do
        let type ← match type with
          | some type => pure ("CONTAINING" :: (← normal spec fuel [] scope type).items)
          | none => pure []
        let by_ ← match by_ with
          | some by_ => pure ("ENCODED" :: "BY" :: (← normalValue spec fuel scope (← form spec fuel scope .objectIdentifier) by_))
          | none => pure []
        pure (type ++ by_)
    return ["("] ++ inner ++ (exception.map fun own => "!" :: own.map (·.text)).getD [] ++ [")"]

def normalElements (spec : Spec) (fuel : Nat) (scope : Scope) (parent : Form) (own : Elements) : Result (List String) := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let two (a : Elements) (word : String) (b : Elements) : Result (List String) := do
      return ["("] ++ (← normalElements spec fuel scope parent a) ++ [word] ++ (← normalElements spec fuel scope parent b) ++ [")"]
    let inner (by_ : Constraint) (of : Form) : Result (List String) := normalConstraint spec fuel scope of by_
    match own with
    | .one written =>
      if parent.builtin == "ObjectClassFieldType" && written.head?.any (·.item == .sign "{") then
        return [objectsHere] ++ namesHere spec spec.fuel scope written
      match normalValue spec fuel scope parent written with
      | .ok own => return own
      | .error why => match readType written with
        | some type => return (← normal spec fuel [] scope type).items
        | none => throw why
    | .includes type => return "INCLUDES" :: (← normal spec fuel [] scope type).items
    | .range low isLowOpen high isHighOpen =>
      let end_ (own : Option Written) (word : String) : Result (List String) := match own with
        | none => pure [word]
        | some written => match normalValue spec fuel scope parent written with
          | .ok own => pure own
          -- A range of recurrences has whole numbers (X.680, 51.13.2).
          | .error _ => do pure [toString (← intOf spec fuel scope [] written)]
      return (← end_ low "MIN") ++ (if isLowOpen then ["<"] else []) ++ [".."] ++ (if isHighOpen then ["<"] else []) ++ (← end_ high "MAX")
    | .size by_ => return "SIZE" :: (← inner by_ (← form spec fuel scope (.integer [])))
    | .alphabet by_ => return "FROM" :: (← inner by_ parent)
    | .component by_ => match parent.kind with
      | .sequenceOf _ place of | .setOf _ place of => return "WITH" :: "COMPONENT" :: (← inner by_ (← form spec fuel place of))
      | _ => throw ⟨"51.8.4", "WITH COMPONENT is not for this type"⟩
    | .components isPartial all => match parent.kind with
      | .sequence own | .set own | .choice own =>
        let all ← all.mapM fun (name, by_, demand) => do
          let some one := own.all.find? (·.name == name) | throw ⟨"51.8.6", s!"`{name}` is no component"⟩
          let by_ ← match by_ with
            | some by_ => inner by_ (← componentForm spec fuel one)
            | none => pure []
          let demand := match demand with
            | some .present => ["PRESENT"]
            | some .absent => ["ABSENT"]
            | some .optional => ["OPTIONAL"]
            | none => []
          return name :: by_ ++ demand
        return ["WITH", "COMPONENTS", "{"] ++ withCommas ((if isPartial then [["..."]] else []) ++ all) ++ ["}"]
      | _ => throw ⟨"51.8.2", "WITH COMPONENTS is not for this type"⟩
    | .pattern written => return "PATTERN" :: written.map (·.text)
    | .settings text => return ["SETTINGS", text]
    | .all => return ["ALL"]
    | .union a b => two a "|" b
    | .intersection a b => two a "^" b
    | .except a b => two a "EXCEPT" b

/-- A value in a normal form: names give way to what they stand for (X.680, C.3.2.3 a, b and g), and numbers, bits, strings, real numbers and
times have one form each (X.680, C.3.2.2 e and f, C.3.2.5 and C.3.2.6). -/
def normalValue (spec : Spec) (fuel : Nat) (scope : Scope) (type : Form) (own : Written) : Result (List String) := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let digits (letter : String) (text : String) : List String := ["'" ++ String.ofList (digitsOf text) ++ "'" ++ letter]
    let value ← valueOf spec fuel scope type own
    match type.kind, value with
    | .integer _, .integer n => return [toString n]
    | .real, .real own => return own.items
    | .objectIdentifier, .arcs own | .relativeOid, .arcs own => return ["{"] ++ own.map toString ++ ["}"]
    | .bitString named, .bits bits =>
      let plain := digits "B" (String.ofList ((withoutZeros bits).map fun bit => if bit then '1' else '0'))
      -- Bits with names are the same with any zeros behind them (X.680, 22.7; C.3.2.5 b).
      if !named.isEmpty then return plain
      match own with
      | [token] => match token.item with
        | .bits text => return digits "B" text
        | .hex text => return digits "H" text
        | _ => return plain
      | _ => return plain
    | .octetString, .octets octets => match own with
      | [token] => match token.item with
        | .bits text => return digits "B" text
        | _ => return digits "H" (String.join (octets.toList.map fun own => String.ofList [Nat.digitChar (own.toNat / 16), Nat.digitChar (own.toNat % 16)]))
      | _ => return []
    | .string name, .string codes =>
      -- (X.680, C.3.2.5 c and g)
      if isUniversalString name then return ["{"] ++ withCommas (codes.map fun code =>
        ["{", s!"{code / 16777216},{code / 65536 % 256},{code / 256 % 256},{code % 256}", "}"]) ++ ["}"]
      else return codes.map toString
    | .useful name, .string codes =>
      let text := codes.map Char.ofNat
      let isUtc := name == "UTCTime"
      let written := if name == "ObjectDescriptor" then none else (GeneralTime.read isUtc text).bind (·.write isUtc)
      return [(written.getD (String.ofList text))]
    | _, .time own => return [own.canonical.write]
    | .sequence members, _ | .set members, _ | .choice members, _ =>
      if own.head?.any (·.item == .sign "{") then
        let all ← (commas (inside own)).mapM fun one => match namedValue? one with
          | some (name, written) => match members.all.find? (·.name == name) with
            | some one => do return name :: (← normalValue spec fuel scope (← componentForm spec fuel one) written)
            | none => throw ⟨"25.20", s!"`{name}` is no component"⟩
          | none => throw ⟨"17.13", "a component has no name"⟩
        return ["{"] ++ withCommas all ++ ["}"]
      else match own with
        | first :: colon :: more =>
          match colon.item == .sign ":", members.all.find? (·.name == first.text) with
          | true, some one => return [first.text, ":"] ++ (← normalValue spec fuel scope (← componentForm spec fuel one) more)
          | _, _ => normalReference spec fuel scope type own
        | _ => normalReference spec fuel scope type own
    | .sequenceOf name place of, _ | .setOf name place of, _ =>
      if !own.head?.any (·.item == .sign "{") then return ← normalReference spec fuel scope type own
      let inner ← form spec fuel place of
      let all ← (commas (inside own)).mapM fun one => match name, namedValue? one with
        | some name, some (_, one) => do return name :: (← normalValue spec fuel scope inner one)
        | _, _ => normalValue spec fuel scope inner one
      return ["{"] ++ withCommas all ++ ["}"]
    | _, _ => return own.map (·.text)

/-- The normal form of a value that a name stands for. -/
def normalReference (spec : Spec) (fuel : Nat) (scope : Scope) (type : Form) (own : Written) : Result (List String) := do
  match fuel with
  | 0 => circle
  | fuel + 1 =>
    let (name, arguments) := referenceOf own
    match spec.find? scope name with
    | some (.parameter place written governor) => match governor.bind readType with
      | some governor => do normalValue spec fuel place (← form spec fuel scope governor) written
      | none => normalValue spec fuel place type written
    | some (.assigned module found) => match bind? scope module found arguments, found.meaning with
      | some inside, .value other written => do normalValue spec fuel inside (← form spec fuel inside other) written
      | _, _ => throw ⟨"14.9", s!"`{name.name}` is no value"⟩
    | none => throw (spec.unknown scope name)
end

end Crypto.Asn1
