import IsoC.Library.Basic


/-!
# Numbers as texts

From a text to a number (C23 7.24.2) and back (C23 7.23.6.2p8), for characters and wide characters alike: a text is a list of their codes. Every conversion gives the exact value, rounded once as the environment says.
-/

namespace IsoC.Library

open Floating (Number Format Direction Mode)

/-! ## From texts -/

/-- The value of a digit, of a letter from `a` or `A` on 10 and more (C23 7.24.2.8p3/3). -/
def digitOf (c : Nat) : Option Nat :=
  if 48 ≤ c && c ≤ 57 then some (c - 48) else if 97 ≤ c && c ≤ 122 then some (c - 87) else if 65 ≤ c && c ≤ 90 then some (c - 55) else none

/-- Whether a character is a digit in this base. -/
def isDigitOf (base : Nat) (c : Nat) : Bool := (digitOf c).any (· < base)

/-- The number that some digits are. -/
def valueOfDigits (base : Nat) (digits : List Nat) : Nat := digits.foldl (fun n c => base * n + (digitOf c).getD 0) 0

/-- What stands in front of a number: whether there is a minus sign, how long a sign is, and the rest (C23 7.24.2.8p3, 7.24.2.6p3/1). -/
def skipFront (text : List Nat) : Bool × Nat × List Nat :=
  match text with
  | 45 :: rest => (true, 1, rest)
  | 43 :: rest => (false, 1, rest)
  | rest => (false, 0, rest)

/-- The integer that a text begins with (C23 7.24.2.8p3/1, 7.24.2.8p3/2, 7.24.2.8p3/4, 7.24.2.8p3/5, 7.24.2.8p4/1, 7.24.2.8p4/2): its sign, its value without that, and how many characters all of it takes. With the base 0 it is as an integer
constant says (C23 7.24.2.8p5/1, 7.24.2.8p5/2, 7.31.4.2.4p5/1, 7.31.4.2.4p5/2, 7.31.4.2.4p3/1 to 7.31.4.2.4p3/5, 7.31.4.2.4p4/1, 7.31.4.2.4p4/2). -/
def integerIn (base : Nat) (text : List Nat) : Option (Bool × Nat × Nat) :=
  let (isNegative, front, rest) := skipFront text
  let prefixed (base' : Nat) (letter : Nat) : Bool := match rest with
    | 48 :: c :: next :: _ => (c = letter || c = letter - 32) && isDigitOf base' next
    | _ => false
  let (base, skipped) :=
    if (base = 0 || base = 16) && prefixed 16 120 then (16, 2)
    else if (base = 0 || base = 2) && prefixed 2 98 then (2, 2)
    else if base = 0 then (if rest.head? = some 48 then 8 else 10, 0)
    else (base, 0)
  let digits := (rest.drop skipped).takeWhile (isDigitOf base)
  if digits.isEmpty then none else some (isNegative, valueOfDigits base digits, front + skipped + digits.length)

/-- What a text resembling a floating constant says (C23 7.24.2.6p3, 7.24.2.6p4/1, 7.24.2.7p4/1, 7.31.4.2.2p4, 7.31.4.2.3p4/1). -/
inductive Resembled where
  /-- A coefficient in the base 10 or 16, and the exponent of 10 or 2 (C23 7.24.2.6p4). -/
  | number (isHexadecimal : Bool) (coefficient : Nat) (exponent : Int)
  | infinity
  | nan (sequence : List Nat)
deriving Repr, Inhabited

/-- A letter as a small one, and anything else as it is. -/
def lowered (c : Nat) : Nat := if 65 ≤ c && c ≤ 90 then c + 32 else c

/-- Whether a text begins with a word, whatever the case of its letters is. -/
def beginsWith (word : String) (text : List Nat) : Bool :=
  (word.toList.map Char.toNat).isPrefixOf (text.map lowered)

/-- The decimal-point character of the locale, as its bytes or as its wide characters (C23 7.1.1p2, 7.11.2p2/7). -/
def pointOf (isWide : Bool) : Lib (List Nat) := do
  let text := ((← localeOf .numeric).texts.lookup "decimal_point").getD "."
  return if isWide then text.toList.map Char.toNat else (bytesOfText text).map (·.toNat)

/-- The longest beginning of a text that resembles a floating constant, an infinity or a NaN (C23 7.24.2.6p3/6), and how many characters it takes. `point` is the decimal-point character (C23 7.24.2.6p7, 7.24.2.7p8, 7.24.2.6p3/1 to
7.24.2.6p3/5, 7.24.2.6p3/7, 7.24.2.7p3/1 to 7.24.2.7p3/8, 7.31.4.2.2p9, 7.31.4.2.3p8, 7.31.4.2.2p3/1 to 7.31.4.2.2p3/7, 7.31.4.2.3p3/1 to 7.31.4.2.3p3/7). -/
def floatingIn (text : List Nat) (point : List Nat := [46]) : Option (Bool × Resembled × Nat) := do
  let (isNegative, front, rest) := skipFront text
  let digits (isHexadecimal : Bool) (rest : List Nat) : Option (List Nat × Nat × List Nat × Nat) :=
    let isDigit := isDigitOf (if isHexadecimal then 16 else 10)
    let whole := rest.takeWhile isDigit
    let behind := rest.drop whole.length
    let (fraction, behind, length) :=
      if !point.isEmpty && point.isPrefixOf behind then
        let others := behind.drop point.length
        let own := others.takeWhile isDigit
        (own, others.drop own.length, whole.length + point.length + own.length)
      else ([], behind, whole.length)
    if whole.isEmpty && fraction.isEmpty then none else some (whole ++ fraction, fraction.length, behind, length)
  let exponent (letter : Nat) (rest : List Nat) : Int × Nat :=
    match rest with
    | c :: others =>
      if lowered c ≠ letter then (0, 0)
      else
        let (isNegative, signs, others) := match others with
          | 45 :: others => (true, 1, others)
          | 43 :: others => (false, 1, others)
          | others => (false, 0, others)
        let own := others.takeWhile (isDigitOf 10)
        if own.isEmpty then (0, 0) else (if isNegative then -(valueOfDigits 10 own : Int) else valueOfDigits 10 own, 1 + signs + own.length)
    | [] => (0, 0)
  let isHexadecimal := match rest with
    | 48 :: c :: others => lowered c = 120 && (digits true others).isSome
    | _ => false
  if isHexadecimal then
    let (own, fraction, behind, length) ← digits true (rest.drop 2)
    let (power, more) := exponent 112 behind
    return (isNegative, .number true (valueOfDigits 16 own) (power - 4 * fraction), front + 2 + length + more)
  match digits false rest with
  | some (own, fraction, behind, length) =>
    let (power, more) := exponent 101 behind
    return (isNegative, .number false (valueOfDigits 10 own) (power - fraction), front + length + more)
  | none =>
    if beginsWith "infinity" rest then return (isNegative, .infinity, front + 8)
    if beginsWith "inf" rest then return (isNegative, .infinity, front + 3)
    if beginsWith "nan" rest then
      match rest.drop 3 with
      | 40 :: others =>
        let own := others.takeWhile fun c => Locale.isAlnum c || c = 95
        if (others.drop own.length).head? = some 41 then return (isNegative, .nan own, front + 5 + own.length)
      | _ => pure ()
      return (isNegative, .nan [], front + 3)
    none

/-- The number in a format, and the exceptions of its rounding. The coefficient and the exponent of a decimal one are those of the text, as far as there is room (C23 7.24.2.7p5, 6.4.5.3p7, 7.24.2.6p5/1, 7.24.2.6p6, 7.24.2.6p9, 7.24.2.7p4/2,
7.24.2.7p7/1, 7.24.2.7p6/1 to 7.24.2.7p6/4, 7.31.4.2.2p8, 7.31.4.2.3p4/2, 7.31.4.2.3p7/1, 7.31.4.2.3p7/2, 7.31.4.2.2p6/1, 7.31.4.2.2p6/2, 7.31.4.2.3p5, 7.31.4.2.3p6/1 to 7.31.4.2.3p6/4, F.3p1/46, F.3p1/48, F.5p3/1 to F.5p3/3,
5.3.5.3.4p11/20). -/
def numberOf (format : Format) (mode : Mode) (isNegative : Bool) : Resembled → Number × Floating.Exceptions
  | .infinity => (.infinity isNegative, {})
  -- What stands in the parentheses is up to the implementation: a number of its own is the payload (C23 7.24.2.6p5/2, 7.24.2.7p7/2).
  | .nan sequence =>
    let payload := match integerIn 0 sequence with
      | some (false, n, length) => if length = sequence.length then n else 0
      | _ => 0
    (.nan isNegative false payload, {})
  | .number isHexadecimal coefficient exponent =>
    let base := if isHexadecimal then 2 else 10
    if coefficient = 0 then
      if format.base = 10 && !isHexadecimal then Floating.round format mode exponent ⟨isNegative, 0, exponent, false⟩ else (.zero format isNegative, {})
    else if format.base = base then Floating.round format mode (if isHexadecimal then 0 else exponent) ⟨isNegative, coefficient, exponent, false⟩
    else
      -- An exponent that is far away from every number of the format need not be written out.
      let bound : Int := 40000 + Nat.log2 coefficient
      let exponent := max (-bound) (min bound exponent)
      let (numerator, denominator) := Floating.fraction base coefficient exponent
      Floating.round format mode 0 (Floating.ofFraction format.base format.precision isNegative numerator denominator)

/-! ## To texts -/

/-- The codes of the characters of a text. -/
def codes (text : String) : List Nat := text.toList.map Char.toNat

/-- A digit, with letters behind 9. -/
def digitCode (isUpper : Bool) (n : Nat) : Nat := if n < 10 then 48 + n else (if isUpper then 55 else 87) + n

/-- The digits of a number, the first one the highest; none for 0. -/
def digitsIn (base : Nat) (isUpper : Bool) (n : Nat) : List Nat :=
  let rec go (fuel n : Nat) (found : List Nat) : List Nat :=
    match fuel with
    | 0 => found
    | fuel + 1 => if n = 0 then found else go fuel (n / base) (digitCode isUpper (n % base) :: found)
  go (Nat.log2 n + 1) n []

/-- At least so many digits, with zeros in front. -/
def padded (digits : List Nat) (least : Nat) : List Nat := List.replicate (least - digits.length) 48 ++ digits

/-- A fraction rounded to an integer, in a direction. -/
def roundedQuotient (direction : Direction) (isNegative : Bool) (numerator denominator : Nat) : Nat :=
  let (quotient, rest) := (numerator / denominator, numerator % denominator)
  if direction.isAway isNegative (quotient % 2 = 1) (rest ≠ 0) (compare (2 * rest) denominator) then quotient + 1 else quotient

/-- A finite number as `ddd.ddd` with so many digits behind the point (C23 7.23.6.2p8/12, 7.23.6.2p8/13 to 7.23.6.2p8/15, 7.31.2.2p8/12 to 7.31.2.2p8/15): all digits in front, and those behind. -/
def fixed (direction : Direction) (isNegative : Bool) (base c : Nat) (q : Int) (precision : Nat) : List Nat × List Nat :=
  let (numerator, denominator) := Floating.fraction base c q
  let n := roundedQuotient direction isNegative (numerator * 10 ^ precision) denominator
  let all := padded (digitsIn 10 false n) (precision + 1)
  (all.take (all.length - precision), all.drop (all.length - precision))

/-- The same as `d.ddd` and an exponent of 10 (C23 7.23.6.2p8/19, 7.23.6.2p8/20, 7.23.6.2p8/22, 7.23.6.2p8/23, 7.31.2.2p8/19, 7.31.2.2p8/20, 7.31.2.2p8/22, 7.31.2.2p8/23): the first digit, those behind it, and the exponent, which is 0 for
zero. -/
def scientific (direction : Direction) (isNegative : Bool) (base c : Nat) (q : Int) (precision : Nat) : Nat × List Nat × Int :=
  if c = 0 then (48, List.replicate precision 48, 0)
  else
    let (numerator, denominator) := Floating.fraction base c q
    -- The exponent is at least this one, and at most one more.
    let guess : Int := ((digitsIn 10 false numerator).length : Int) - (digitsIn 10 false denominator).length - 1
    let isMore := if 0 ≤ guess + 1 then denominator * 10 ^ (guess + 1).toNat ≤ numerator else denominator ≤ numerator * 10 ^ (-(guess + 1)).toNat
    let exponent := if isMore then guess + 1 else guess
    let shift : Int := precision - exponent
    let n := if 0 ≤ shift then roundedQuotient direction isNegative (numerator * 10 ^ shift.toNat) denominator else roundedQuotient direction isNegative numerator (denominator * 10 ^ (-shift).toNat)
    -- Rounding can give one digit more.
    let (n, exponent) := if 10 ^ (precision + 1) ≤ n then (n / 10, exponent + 1) else (n, exponent)
    let all := padded (digitsIn 10 false n) (precision + 1)
    (all.headD 48, all.tail, exponent)

/-- An exponent with its sign and at least so many digits. -/
def exponentCodes (letter : Nat) (least : Nat) (n : Int) : List Nat :=
  letter :: (if n < 0 then 45 else 43) :: padded (digitsIn 10 false n.natAbs) least

/-- `.` and the digits behind it; the point is there when a digit is, or when it is asked for (C23 7.23.6.2p6/13, 7.23.6.2p6/14, 7.31.2.2p6/13, 7.31.2.2p6/14). -/
def withPoint (isAlternative : Bool) (digits : List Nat) : List Nat := if digits.isEmpty && !isAlternative then [] else 46 :: digits

/-- Without the zeros at the end (C23 7.23.6.2p8/30). -/
def withoutZeros (digits : List Nat) : List Nat := (digits.reverse.dropWhile (· = 48)).reverse

/-- The first digits that a number can have which isn't normalized, each by how far all of it is shifted for that (C23 7.23.6.2p8/32, 7.31.2.2p8/32): 0 where the exponent is as small as it gets, and more where it is smaller than that. -/
def shiftsOfSubnormal (format : Format) (c : Nat) : Nat := format.precision - Floating.digits 2 c + 1

/-- A finite binary number as `0xh.hhhp±d` (C23 7.23.6.2p8/32), without the `0x`: in front of the point there stands the first digit, which has as many bits as are left when those behind it have four each (C23 7.23.6.2p8/33 to
7.23.6.2p8/35, 7.23.6.2p11, 7.31.2.2p8/33 to 7.31.2.2p8/35, 7.31.2.2p11). -/
def hexadecimal (format : Format) (direction : Direction) (isNegative : Bool) (c : Nat) (q : Int) (precision : Option Nat) (isAlternative isUpper : Bool) (shifted : Nat) : List Nat :=
  let behind := (format.precision - 1) / 4
  let letter := if isUpper then 80 else 112
  if c = 0 then 48 :: withPoint isAlternative (List.replicate (precision.getD 0) 48) ++ exponentCodes letter 1 0
  else
    -- All of the precision is used, so that the first digit is not 0 for a normalized number.
    let shift := format.precision - Floating.digits 2 c
    let isSubnormal := q - shift < format.leastQuantum
    -- Of any other one nobody knows the first digit.
    let (c, q) := if isSubnormal then (c * 2 ^ min shifted shift, q - min shifted shift) else (c * 2 ^ shift, q - shift)
    let (n, count) := match precision with
      | some precision =>
        if precision < behind then (roundedQuotient direction isNegative c (16 ^ (behind - precision)), precision) else (c * 16 ^ (precision - behind), precision)
      | none => (c, behind)
    -- Rounding can carry into a second digit in front of the point, where there is room for one only: then all digits but the first one are 0, and the number is the same with an exponent that is greater by four.
    let hasCarried := 16 ≤ n / 16 ^ count
    let (n, q) := if hasCarried then (n / 16, q + 4) else (n, q)
    let first := n / 16 ^ count
    let digits := padded (digitsIn 16 isUpper (n % 16 ^ count)) count
    let digits := if precision.isNone then withoutZeros digits else digits
    digitCode isUpper first :: withPoint isAlternative digits ++ exponentCodes letter 1 (q + 4 * behind)

/-- A decimal number in the style of `a` (C23 7.23.6.2p8/37 to 7.23.6.2p8/44, 7.31.2.2p8/37 to 7.31.2.2p8/44): its coefficient and its exponent can be read from it. -/
def decimalStyle (format : Format) (direction : Direction) (isNegative : Bool) (c : Nat) (q : Int) (precision : Option Nat) (isAlternative isUpper : Bool) : List Nat :=
  let length (c : Nat) : Nat := (digitsIn 10 false c).length
  let (c, q) := match precision with
    | some precision =>
      if precision = 0 || format.precision ≤ precision || length c ≤ precision then (c, q)
      else
        let less := length c - precision
        let n := roundedQuotient direction isNegative c (10 ^ less)
        if length n = precision then (n, q + less) else (n / 10, q + less + 1)
    | none => (c, q)
  let n := max 1 (length c)
  if -(n + 5 : Int) ≤ q && q ≤ 0 then
    let all := padded (digitsIn 10 false c) ((-q).toNat + 1)
    all.take (all.length - (-q).toNat) ++ withPoint isAlternative (all.drop (all.length - (-q).toNat))
  else
    let all := padded (digitsIn 10 false c) 1
    all.headD 48 :: withPoint isAlternative all.tail ++ exponentCodes (if isUpper then 69 else 101) 1 (if c = 0 then q else q + n - 1)

/-- How an implementation writes an infinity and a NaN (C23 7.23.6.2p8/16, 7.23.6.2p8/17): the long word or the short one, and what stands in the parentheses behind `nan`, or nothing (C23 7.23.6.2p8/18, 7.31.2.2p8/16 to 7.31.2.2p8/18). -/
def specialCodes (library : LibraryProfile) (isUpper : Bool) (x : Number) : List Nat :=
  let cased (word : String) : List Nat := codes (if isUpper then word.map Char.toUpper else word)
  match x with
  | .infinity _ => cased (if library.writesInfinityWhole then "infinity" else "inf")
  | _ => cased "nan" ++ match library.sequenceOfNan x with
    | some own => codes ("(" ++ own ++ ")")
    | none => []

/-- A floating-point number in one of the styles `a`, `e`, `f` and `g`, without its sign and without `0x` (C23 7.23.6.2p8/21, 7.23.6.2p8/24, 7.23.6.2p8/25, 7.23.6.2p8/31, 7.23.6.2p8/36, 7.23.6.2p6/15, 7.31.2.2p6/15, 7.31.2.2p8/21,
7.31.2.2p8/24 to 7.31.2.2p8/31, 7.31.2.2p8/36). -/
def floatingCodes (library : LibraryProfile) (format : Format) (direction : Direction) (style : Nat) (precision : Option Nat) (isAlternative : Bool) (x : Number) (shifted : Nat := 0) : List Nat :=
  let isUpper := style < 97
  match x with
  | .infinity _ | .nan .. => specialCodes library isUpper x
  | .finite s c q =>
    let base := format.base
    let inF (precision : Nat) (isShort : Bool) : List Nat :=
      let (front, behind) := fixed direction s base c q precision
      front ++ withPoint isAlternative (if isShort then withoutZeros behind else behind)
    let inE (precision : Nat) (isShort : Bool) : List Nat :=
      let (first, behind, exponent) := scientific direction s base c q precision
      first :: withPoint isAlternative (if isShort then withoutZeros behind else behind) ++ exponentCodes (if isUpper then 69 else 101) 2 exponent
    match lowered style with
    | 102 => inF (precision.getD 6) false
    | 101 => inE (precision.getD 6) false
    | 103 =>
      -- C23 7.23.6.2p8/26 to 7.23.6.2p8/29
      let p := max 1 (precision.getD 6)
      let (_, _, exponent) := scientific direction s base c q (p - 1)
      if -4 ≤ exponent && exponent < p then inF (p - 1 - exponent).toNat (!isAlternative) else inE (p - 1) (!isAlternative)
    | _ => if base = 10 then decimalStyle format direction s c q precision isAlternative isUpper else hexadecimal format direction s c q precision isAlternative isUpper shifted

/-- Whether a finite number is exactly what some characters say, and wasn't rounded for them (C23 F.3p1/47, F.3p1/49). -/
def saysExactly (format : Format) (x : Number) (isHexadecimal : Bool) (digits : List Nat) : Bool :=
  match x, floatingIn ((if isHexadecimal then [48, 120] else []) ++ digits) with
  | .finite _ c q, some (_, .number _ coefficient exponent, _) =>
    let (a, b) := Floating.fraction format.base c q
    let (a', b') := Floating.fraction (if isHexadecimal then 2 else 10) coefficient exponent
    a * b' = a' * b
  | _, _ => true

end IsoC.Library
