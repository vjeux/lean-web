import IsoC.Arithmetic
import IsoC.Tokens

/-!
# Constants and string literals

Which type a constant has, and which value (C23 6.4.5, 6.4.6).
-/

namespace IsoC

/-- The types of an integer constant without the suffix for a bit-precise one, in their order: Table 6.2 (C23 6.4.5.2p6). `hasU` and `longs` say what its suffix has: `u`, and how many `l` (C23 6.4.5.3p1/3 to 6.4.5.3p1/8). -/
def typesOfConstant (isDecimal hasU : Bool) (longs : Nat) : List IntegerType :=
  let ranks := [Standard.int, .long, .longLong].drop longs
  ranks.flatMap fun of =>
    if hasU then [.standard false of]
    else if isDecimal then [.standard true of]
    else [.standard true of, .standard false of]

/-- The value of an integer constant and its type: the first one in its list that can have the value, and otherwise an extended one that can (C23 6.4.5.2p6, 6.4.5.2p7/1 to 6.4.5.2p7/5). With none of them it has no type, which breaks the
constraint of C23 6.4.5.1p2, 6.4.5.3p1/9, 6.4.5.3p1/10. -/
def integerConstant (profile : Profile) (text : String) : Except Stop (Nat × IntegerType) := do
  if let some (isSigned, number) := extendedSuffix? profile text then
    let some (n, _, _) := integerConstant? profile (text.dropEnd (IntegerType.extendedSuffix isSigned number).length).toString | refuse "6.4.5.2" 1
    return (n, .extended isSigned number)
  let some (n, isDecimal, suffix) := integerConstant? profile text | refuse "6.4.5.2" 1
  let letters := suffix.toList.map Char.toLower
  let hasU := letters.contains 'u'
  if letters.contains 'w' then
    -- The smallest width that has the value, and a sign where it isn't unsigned.
    let bits := Nat.log2 n + (if n = 0 then 0 else 1)
    let width := if hasU then max 1 bits else max 2 (bits + 1)
    if profile.integers.mostBits < width then refuse "6.4.5.1" 2
    return (n, .bitPrecise (!hasU) width)
  let types := typesOfConstant isDecimal hasU (letters.filter (· = 'l')).length
  match types.find? (profile.integers.represents · n) with
  | some type => return (n, type)
  | none =>
    let extended := (List.range profile.integers.extended.length).flatMap fun number =>
      (if types.all (fun own => !profile.integers.isSigned own) then [] else [IntegerType.extended true number])
        ++ (if types.all profile.integers.isSigned then [] else [IntegerType.extended false number])
    match extended.find? (profile.integers.represents · n) with
    | some type => return (n, type)
    | none => refuse "6.4.5.1" 2

/-- The digits of a floating constant, the number of its digits behind the period, its exponent, and its suffix (C23 6.4.5.3p3/1 to 6.4.5.3p3/5). -/
def partsOfFloating (text : String) : Option (Bool × Nat × Nat × Int × String) := do
  let characters := (text.toList.filter (· ≠ '\'')).map Char.toLower
  let isHexadecimal := characters.take 2 = ['0', 'x']
  let rest := if isHexadecimal then characters.drop 2 else characters
  let isDigit (c : Char) : Bool := if isHexadecimal then (hexadecimalValue c).isSome else c.isDigit
  let whole := rest.takeWhile isDigit
  let rest := rest.drop whole.length
  let (fraction, rest) := match rest with
    | '.' :: rest => let own := rest.takeWhile isDigit; (own, rest.drop own.length)
    | rest => ([], rest)
  let (exponent, rest) := match rest with
    | c :: rest =>
      if c = (if isHexadecimal then 'p' else 'e') then
        let (isNegative, rest) := match rest with
          | '-' :: rest => (true, rest)
          | '+' :: rest => (false, rest)
          | rest => (false, rest)
        let digits := rest.takeWhile Char.isDigit
        let n : Int := valueOf 10 (digits.filterMap hexadecimalValue)
        (if isNegative then -n else n, rest.drop digits.length)
      else (0, c :: rest)
    | [] => (0, [])
  let digits := (whole ++ fraction).filterMap hexadecimalValue
  if digits.isEmpty then none
  return (isHexadecimal, valueOf (if isHexadecimal then 16 else 10) digits, fraction.length, exponent, String.ofList rest)

/-- The value of a floating constant, in the format in which constants of its type are evaluated (C23 5.3.5.3.3p26, 6.4.5.3p6/1), and its type (C23 6.4.5.3). It is converted once, as if at translation time, in the direction that holds
there, and raises nothing when the program runs (C23 6.4.5.3p8/1 to 6.4.5.3p8/3, 6.4.5.3p4/1 to 6.4.5.3p4/3, 6.4.5.3p7/1 to 6.4.5.3p7/8, 6.4.5.3p11, H.5.2p6, 5.3.5.3.4p11/20, 6.4.5.3p2, H.5.2p4). -/
def floatingConstant (profile : Profile) (direction : Floating.Direction) (text : String) : Except Stop (Floating.Number × FloatingType) := do
  let some (isHexadecimal, digits, fraction, exponent, suffix) := partsOfFloating text | refuse "6.4.5.3" 1
  let some type := floatingSuffix profile suffix | (if (furtherSuffix? suffix).isSome && profile.floating.hasAnnexH then undefined "H.5.2" 4 else refuse "6.4.5.3" 1)
  if type.isDecimal && !profile.floating.hasDecimal then refuse "6.7.3.1" 3
  -- What Annex H says of its suffixes is no constraint (C23 H.5.2p3).
  if isHexadecimal && type.isDecimal then (if (furtherSuffix? suffix).isSome then undefined "H.5.2" 3 else refuse "6.4.5.3" 2)
  let format := profile.format (type.evaluated profile)
  let mode := profile.mode direction
  -- C23 6.4.5.3p4/4, 6.4.5.3p4/5
  let near (own : Floating.Number × Floating.Exceptions) : Floating.Number :=
    let moved := profile.floating.missesConstant text
    if !own.2.inexact || moved = 0 then own.1 else if 0 < moved then Floating.nextUp format own.1 else Floating.nextDown format own.1
  if isHexadecimal then
    return ((Floating.round format mode 0 (if format.base = 2 then ⟨false, digits, exponent - 4 * fraction, false⟩
      else let (numerator, denominator) := Floating.fraction 2 digits (exponent - 4 * fraction); Floating.ofFraction format.base format.precision false numerator denominator)).1, type)
  -- A decimal one keeps the number of its digits, as far as there is room (C23 6.4.5.3p7).
  if format.base = 10 then return ((Floating.round format mode (exponent - fraction) ⟨false, digits, exponent - fraction, false⟩).1, type)
  let (numerator, denominator) := Floating.fraction 10 digits (exponent - fraction)
  return (near (Floating.round format mode 0 (Floating.ofFraction format.base format.precision false numerator denominator)), type)

/-! ## String literals -/

/-- The encoding of string literals that stand next to each other: those with a prefix have the same one, and the others get it (C23 6.4.6p2, 6.4.6p5/2). -/
def encodingOf (texts : List String) : Except Stop Encoding := do
  let prefixes := (texts.map fun text => (literalOf text).1).filter (· ≠ .ordinary) |>.eraseDups
  match prefixes with
  | [] => return .ordinary
  | [own] => return own
  | _ => refuse "6.4.6" 2

/-- The elements of the array for some string literals, with the zero at its end (C23 6.4.6p6/1, 5.3.1p2/2), and their type. -/
def stringLiteral (profile : Profile) (texts : List String) : Except Stop (List Nat × IntegerType × Encoding) := do
  let encoding ← encodingOf texts
  let mut units : List Nat := []
  for text in texts do
    let (_, inside) := literalOf text
    let elements ← elementsOf inside.length inside
    for element in elements do checkElement profile encoding element
    units := units ++ elements.flatMap (unitsOf profile encoding)
  return (units ++ [0], encoding.type profile, encoding)

/-- The bytes of such an array (C23 6.4.6p6). -/
def bytesOfUnits (profile : Profile) (type : IntegerType) (units : List Nat) : List Byte :=
  units.flatMap fun (unit : Nat) => integerBytes profile type (unit : Int)

end IsoC
