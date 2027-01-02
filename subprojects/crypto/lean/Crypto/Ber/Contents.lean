import Crypto.Asn1.Values
import Crypto.Ber.Tree

/-!
# Contents octets: numbers, bits and identifiers

What the contents of an encoding are for the types that say nothing of others (X.690, 8.2 to 8.6 and 8.19 to 8.22). What is written is what CER and DER
ask for (X.690, 11), with BER's choices as arguments where they are choices of a form; what is read is all that BER allows.

A comment names a sentence of X.690 by its place and says in other words what it asks for (spec 003 FR14).
-/

namespace Crypto.Ber

open Crypto.Asn1

/-! ## Whole numbers and truth values -/

/-- How many octets a whole number needs with its sign: one at least (X.690, 8.3.1, sentence 2, and 8.3.2). -/
def signedCount (n : Int) : Nat :=
  let own := if n < 0 then (-n - 1).toNat else n.toNat
  if own = 0 then 1 else (own.log2 + 1) / 8 + 1

/-- A whole number as two's complement in the fewest octets (X.690, 8.3.2 and 8.3.3). -/
def writeInteger (n : Int) : Octets :=
  -- [RFC 3217: 4.3/10; RFC 3370: 4.3.2/12; 5.2/9]
  let count := signedCount n
  -- [RFC 3370: 4.3.2/12]
  octetsOf count (n % (2 ^ (8 * count) : Nat)).toNat

/-- The number that octets are in two's complement: bit 8 of the first one counts below zero (X.690, 8.3.3, sentences 2 to 4). -/
def signedOf (own : Octets) : Int :=
  match own with
  | [] => 0
  | b :: _ => (numberOf own : Int) - if b < 128 then 0 else (2 ^ (8 * own.length) : Nat)

/-- One octet or more, whose first nine bits are not all the same (X.690, 8.3.1 and 8.3.2). -/
def readInteger (own : Octets) : Except Fault Int :=
  match own with
  | [] => .error ⟨"X.690, 8.3.1", "a whole number has no octets"⟩
  | a :: b :: _ =>
    if a = 0 && b < 128 || a = 255 && 128 ≤ b then .error ⟨"X.690, 8.3.2", "a whole number has more octets than it needs"⟩ else .ok (signedOf own)
  | _ => .ok (signedOf own)

/-- FALSE is zero and TRUE is any other octet (X.690, 8.2.1 and 8.2.2). -/
def readBoolean : Octets → Except Fault Bool
  | [b] => .ok (b != 0)
  | _ => .error ⟨"X.690, 8.2.1", "a BOOLEAN has not one octet"⟩

/-! ## Real numbers -/

/-- The octets of a number of base 2 with its sign, its base 2, 8 or 16 (`log` is 1, 3 or 4), a factor of two below that base, an exponent and a
mantissa (X.690, 8.5.7 to 8.5.7.5). An exponent of more than three octets says before it how many it has (X.690, 8.5.7.4 d). -/
def writeBinaryReal (log : Nat) (mantissa exponent : Int) : Octets :=
  let power := writeInteger (exponent.fdiv log)
  let factor := (exponent.fmod log).toNat
  let base := if log = 3 then 1 else if log = 4 then 2 else 0
  let format := min power.length 4 - 1
  let n := mantissa.natAbs
  (128 + (if mantissa < 0 then 64 else 0) + 16 * base + 4 * factor + format).toUInt8 ::
    ((if format = 3 then [power.length.toUInt8] else []) ++ power ++ octetsOf (countOf n) n)

/-- The characters of a number of base 10: a minus for one below zero, digits of which neither the first nor the last is zero, a full stop, `E`, and
the exponent, `+0` for zero (X.690, 11.3.2.2 to 11.3.2.6). -/
def decimalText (mantissa exponent : Int) : String :=
  s!"{mantissa}.E{if exponent = 0 then "+0" else toString exponent}"

/-- Nothing for plus zero (X.690, 8.5.2), one octet for a special value or minus zero (X.690, 8.5.3 and 8.5.9), and the two kinds of numbers by
their base (X.690, 8.5.4 to 8.5.6). `log` is BER's choice of a base; it is 1 in CER and DER, with an odd mantissa and no factor (X.690, 11.3.1),
and numbers of base 10 have form NR3 (X.690, 11.3.2.1). -/
def writeReal (log : Nat) : Real → Octets
  | .plusZero => []
  | .plusInfinity => [0x40]
  | .minusInfinity => [0x41]
  | .notANumber => [0x42]
  | .minusZero => [0x43]
  | .binary mantissa exponent => writeBinaryReal log mantissa exponent
  | .decimal mantissa exponent => 3 :: (decimalText mantissa exponent).toList.map fun c => c.toNat.toUInt8

/-- A sign before some characters: whether it's a minus, and what is behind it. -/
def takeSign : List Char → Bool × List Char
  | '-' :: rest => (true, rest)
  | '+' :: rest => (false, rest)
  | rest => (false, rest)

/-- A number in one of the three forms of ISO 6093 (X.690, 8.5.8): spaces, a sign, digits (form 1), a decimal mark among or behind them (form 2), and
an exponent (form 3). -/
def readDecimal (form : Nat) (text : List Char) : Option Real := do
  let number (own : List Char) : Int := (own.foldl (fun n c => 10 * n + (c.toNat - 48)) 0 : Nat)
  let (isNegative, text) := takeSign (text.dropWhile (· == ' '))
  let (whole, text) := text.span (·.isDigit)
  let (mark, text) := match text with
    | '.' :: rest | ',' :: rest => (true, rest)
    | rest => (false, rest)
  let (fraction, text) := if mark then text.span (·.isDigit) else ([], text)
  guard (!(whole ++ fraction).isEmpty)
  let exponent : Int ← match form, mark, text with
    | 1, false, [] | 2, true, [] => some 0
    | 3, _, e :: rest => do
      let (isBelow, digits) := takeSign rest
      guard ((e == 'E' || e == 'e') && !digits.isEmpty && digits.all (·.isDigit))
      some (if isBelow then -number digits else number digits)
    | _, _, _ => none
  let mantissa := number (whole ++ fraction)
  return .of false (if isNegative then -mantissa else mantissa) (exponent - fraction.length)

/-- The exponent of a number of base 2 and what is behind it, by the format that the first octet says (X.690, 8.5.7.4). -/
def readExponent (format : Nat) (own : Octets) : Except Fault (Int × Octets) := do
  if format < 3 then
    let some (power, rest) := takeOctets (format + 1) own | throw ⟨"X.690, 8.5.7.4", "the exponent has no end"⟩
    return (signedOf power, rest)
  let count :: rest := own | throw ⟨"X.690, 8.5.7.4 d", "there is no exponent"⟩
  let some (power, rest) := takeOctets count.toNat rest | throw ⟨"X.690, 8.5.7.4 d", "the exponent has no end"⟩
  match readInteger power with
  | .ok n => return (n, rest)
  | .error _ => throw ⟨"X.690, 8.5.7.4 d", "the exponent has no octets, or its first nine bits are the same"⟩

/-- All that BER allows for a value of REAL (X.690, 8.5). -/
def readReal (own : Octets) : Except Fault Real := do
  let first :: rest := own | return .plusZero
  let bits := first.toNat
  if 128 ≤ bits then
    let log ← match bits / 16 % 4 with
      | 0 => pure 1
      | 1 => pure 3
      | 2 => pure 4
      | _ => throw ⟨"X.690, 8.5.7.2", "this base is reserved"⟩
    let (power, rest) ← readExponent (bits % 4) rest
    let n := numberOf rest
    if n = 0 then throw ⟨"X.690, 8.5.7", "the mantissa is zero"⟩
    let mantissa : Int := (n * 2 ^ (bits / 4 % 4) : Nat)
    return .of true (if bits / 64 % 2 = 1 then -mantissa else mantissa) (power * (log : Nat))
  else if 64 ≤ bits then
    match own with
    | [0x40] => return .plusInfinity
    | [0x41] => return .minusInfinity
    | [0x42] => return .notANumber
    | [0x43] => return .minusZero
    | _ => throw ⟨"X.690, 8.5.9", "this special value is reserved"⟩
  else
    if bits = 0 || 3 < bits then throw ⟨"X.690, 8.5.8", "this form of numbers is reserved"⟩
    match readDecimal bits (rest.map fun b => Char.ofNat b.toNat) with
    | some .plusZero => throw ⟨"X.690, 8.5.2", "a zero has digits"⟩
    | some own => return own
    | none => throw ⟨"X.690, 8.5.8", "this is no number of its form"⟩

/-! ## Strings of bits -/

/-- How many bits of the last octet are not used, and the bits, the first one in bit 8 of the first octet (X.690, 8.6.2 to 8.6.2.3), with zeros in
the unused ones (X.690, 11.2.1). -/
def writeBits (own : List Bool) : Octets :=
  ((8 - own.length % 8) % 8).toUInt8 :: (octetsOfBits own).toList

/-- Zero to seven unused bits, whatever they are, and none where there is no octet (X.690, 8.6.2.2 and 8.6.2.3). -/
def readBits : Octets → Except Fault (List Bool)
  | [] => .error ⟨"X.690, 8.6.2", "the first octet is not there"⟩
  | unused :: rest =>
    if 7 < unused then .error ⟨"X.690, 8.6.2.2", "more than seven bits are unused"⟩
    else if rest.isEmpty && unused != 0 then .error ⟨"X.690, 8.6.2.3", "an empty string has unused bits"⟩
    else .ok ((rest.flatMap fun b => bitsOf 8 b.toNat).take (8 * rest.length - unused.toNat))

/-! ## Object identifiers -/

/-- The first two arcs as one number, 40 × X + Y, and then each arc by itself (X.690, 8.19.2 to 8.19.5). None for what no node of the tree has: X is
below 3, and Y below 40 for the first two (X.690, 8.19.4, sentence 4). -/
def writeArcs : List Nat → Option Octets
  | x :: y :: more => if x < 2 && y < 40 || x = 2 then some (((40 * x + y) :: more).flatMap writeGroups) else none
  | _ => none

/-- Each arc by itself (X.690, 8.20.2 to 8.20.4). -/
def writeRelativeArcs (own : List Nat) : Octets := own.flatMap writeGroups

/-- One number behind the other. `fuel` is how many octets there are. -/
def readNumbers : (fuel : Nat) → Octets → Option (List Nat)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, own => do
    let (n, rest) ← readNumber own
    return n :: (← readNumbers fuel rest)

/-- One arc more than there are numbers (X.690, 8.19.3), for the first number is two of them (X.690, 8.19.4). -/
def readArcs (own : Octets) : Except Fault (List Nat) :=
  match readNumbers own.length own with
  | some (n :: more) => .ok (if n < 40 then 0 :: n :: more else if n < 80 then 1 :: (n - 40) :: more else 2 :: (n - 80) :: more)
  | some [] => .error ⟨"X.690, 8.19.2", "there is no subidentifier"⟩
  | none => .error ⟨"X.690, 8.19.2", "a subidentifier has no end, or begins with zeros"⟩

/-- As many arcs as numbers (X.690, 8.20.3), one at least, for the notation has none without any (X.680, 33.3). -/
def readRelativeArcs (own : Octets) : Except Fault (List Nat) :=
  match readNumbers own.length own with
  | some [] | none => .error ⟨"X.690, 8.20.2", "a subidentifier is not there, has no end, or begins with zeros"⟩
  | some own => .ok own

/-! ## UTF-8 and resource identifiers -/

/-- A character of ISO/IEC 10646 in the fewest octets of UTF-8, up to six of them (X.690, 8.21.2, sentence 2, and 8.23.10). -/
def writeUtf8 (code : Nat) : Octets :=
  if code < 128 then [code.toUInt8]
  else
    let count := if code < 2 ^ 11 then 2 else if code < 2 ^ 16 then 3 else if code < 2 ^ 21 then 4 else if code < 2 ^ 26 then 5 else 6
    (256 - 2 ^ (8 - count) + code >>> (6 * (count - 1))).toUInt8 ::
      ((List.range (count - 1)).reverse.map fun i => (128 + (code >>> (6 * i)) % 64).toUInt8)

/-- The characters that octets are in UTF-8, each in the fewest octets. `fuel` is how many octets there are. -/
def readUtf8 : (fuel : Nat) → Octets → Option (List Nat)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, b :: rest => do
    let own := b.toNat
    if own < 128 then return own :: (← readUtf8 fuel rest)
    if own < 192 || 254 ≤ own then none
    let count := if own < 224 then 2 else if own < 240 then 3 else if own < 248 then 4 else if own < 252 then 5 else 6
    let (more, rest) ← takeOctets (count - 1) rest
    guard (more.all fun b => b.toNat / 64 = 2)
    let code := more.foldl (fun n b => 64 * n + b.toNat % 64) (own - (256 - 2 ^ (8 - count)))
    guard (writeUtf8 code = b :: more)
    return code :: (← readUtf8 fuel rest)

/-- The labels with a stroke before each, or between them, in UTF-8 (X.690, 8.21.2 and 8.22.2). -/
def writeLabels (isRelative : Bool) (own : List String) : Octets :=
  let text := "/".intercalate own
  ((if isRelative then text else "/" ++ text).toList.map Char.toNat).flatMap writeUtf8

def readLabels (isRelative : Bool) (own : Octets) : Except Fault (List String) := do
  let rule := if isRelative then "X.690, 8.22.2" else "X.690, 8.21.2"
  let some codes := readUtf8 own.length own | throw ⟨rule, "this is no UTF-8"⟩
  if codes.any fun code => 0x10FFFF < code || 0xD800 ≤ code && code < 0xE000 then throw ⟨rule, "this is no character"⟩
  let text := String.ofList (codes.map Char.ofNat)
  if !isIri isRelative text then throw ⟨rule, "this is no resource identifier"⟩
  return (labels text).filterMap fun token => if token.item == .sign "/" then none else some token.text

/-! ## Names of the rules -/

/-- The object identifier of a set of rules, its resource identifier and its description (X.690, 12.2 to 12.4). -/
def Rules.names (own : Rules) : Option (List Nat × List String × String) := do
  let items ← Gen.encodingRules[match own with
    | .basic => 0
    | .canonical => 1
    | .distinguished => 2]?
  let parts := (items.drop 1).takeWhile (· != .sign "}")
  let arcs ← arcsOf (fun _ _ => none) [] (oidParts (tokensOf parts))
  let [.quoted iri, .quoted description] := items.drop (parts.length + 2) | none
  return (arcs, (iri.splitOn "/").drop 1, description)

/-- The rules that an object identifier names: for a value of one type of ASN.1, whose encoding says itself where it ends (X.690, 12.1 and 12.5). Beside the
name of an abstract syntax they can only stand where all of its values are of one such type (X.690, 12.6). -/
def Rules.named? (arcs : List Nat) : Option Rules :=
  [Rules.basic, .canonical, .distinguished].find? fun own => own.names.any (·.1 == arcs)

end Crypto.Ber
