import IsoC.Floating.Number

/-!
# The bits of a number in an interchange format

ISO/IEC 60559 gives each of its interchange formats an encoding, and to the decimal ones two: the coefficient is a binary number, or three digits of it at a time are ten bits (C23 7.12.17.1p1, H.2.2p1).
-/

namespace IsoC.Floating

/-- The bits of a binary number: the sign, the exponent and the digits behind the first one. A format with more than one byte in front of that digit has it, too. -/
def bitsOfBinary (format : Format) (hasLeading : Bool) (exponentBits : Nat) (x : Number) : Nat :=
  let digits := if hasLeading then format.precision else format.precision - 1
  let made (isNegative : Bool) (exponent digits' : Nat) : Nat :=
    (if isNegative then 2 ^ (exponentBits + digits) else 0) + exponent * 2 ^ digits + digits'
  let leading := 2 ^ (format.precision - 1)
  match x with
  | .infinity s => made s (2 ^ exponentBits - 1) (if hasLeading then leading else 0)
  | .nan s isSignaling payload =>
    let quiet := 2 ^ (format.precision - 2)
    let payload := payload % quiet
    -- A signaling one has to be told from infinity by its other digits.
    made s (2 ^ exponentBits - 1) ((if hasLeading then leading else 0) + (if isSignaling then max payload 1 else quiet + payload))
  | .finite s c q =>
    if c < leading then made s 0 c
    else made s (q - format.leastQuantum + 1).toNat (if hasLeading then c else c - leading)

/-- The number that such bits are. -/
def binaryOfBits (format : Format) (hasLeading : Bool) (exponentBits : Nat) (bits : Nat) : Number :=
  let digits := if hasLeading then format.precision else format.precision - 1
  let leading := 2 ^ (format.precision - 1)
  let (isNegative, exponent, own) := (bits / 2 ^ (exponentBits + digits) % 2 == 1, bits / 2 ^ digits % 2 ^ exponentBits, bits % 2 ^ digits)
  if exponent = 2 ^ exponentBits - 1 then
    let own := own % leading
    if own = 0 then .infinity isNegative
    else
      let quiet := 2 ^ (format.precision - 2)
      .nan isNegative (own < quiet) (own % quiet)
  else if exponent = 0 then .finite isNegative own format.leastQuantum
  else
    let coefficient := if hasLeading then own else own + leading
    .finite isNegative coefficient (format.leastQuantum + exponent - 1)

/-- Three decimal digits as ten bits: a digit below 8 has its three bits, and of one from there on only the last bit says which one it is. -/
def packThree (n : Nat) : Nat :=
  let (a, b, c) := (n / 100 % 10, n / 10 % 10, n % 10)
  let (x, y, z) := (a % 2, b % 2, c % 2)
  -- The bits in the middle of a digit below 8.
  let middle (own : Nat) : Nat := own / 2
  match decide (8 ≤ a), decide (8 ≤ b), decide (8 ≤ c) with
  | false, false, false => a * 128 + b * 16 + c
  | false, false, true => a * 128 + b * 16 + 8 + z
  | false, true, false => a * 128 + middle c * 32 + y * 16 + 10 + z
  | true, false, false => middle c * 256 + x * 128 + b * 16 + 12 + z
  | true, true, false => middle c * 256 + x * 128 + y * 16 + 14 + z
  | true, false, true => middle b * 256 + x * 128 + 32 + y * 16 + 14 + z
  | false, true, true => a * 128 + 64 + y * 16 + 14 + z
  | true, true, true => x * 128 + 96 + y * 16 + 14 + z

/-- The digits that ten bits are, also for those that `packThree` never gives. -/
def unpackThree (bits : Nat) : Nat :=
  let bit (at_ : Nat) : Nat := bits / 2 ^ at_ % 2
  let (a, b, c) := (bits / 128 % 8, bits / 16 % 8, bits % 8)
  let (x, y, z) := (bit 7, bit 4, bit 0)
  let digits : Nat × Nat × Nat :=
    if bit 3 = 0 then (a, b, c)
    else match bit 2, bit 1 with
      | 0, 0 => (a, b, 8 + z)
      | 0, _ => (a, 8 + y, bits / 32 % 4 * 2 + z)
      | _, 0 => (8 + x, b, bits / 256 % 4 * 2 + z)
      | _, _ => match bit 6, bit 5 with
        | 0, 0 => (8 + x, 8 + y, bits / 256 % 4 * 2 + z)
        | 0, _ => (8 + x, bits / 256 % 4 * 2 + y, 8 + z)
        | _, 0 => (a, 8 + y, 8 + z)
        | _, _ => (8 + x, 8 + y, 8 + z)
  digits.1 * 100 + digits.2.1 * 10 + digits.2.2

/-- A number below 1000^count as so many groups of three digits, and back. -/
def packAll (count n : Nat) : Nat := (List.range count).foldl (fun found i => found + packThree (n / 1000 ^ i % 1000) * 1024 ^ i) 0
def unpackAll (count bits : Nat) : Nat := (List.range count).foldl (fun found i => found + unpackThree (bits / 1024 ^ i % 1024) * 1000 ^ i) 0

/-- The bits of a decimal number in a format of this width, in one of its two encodings (C23 7.12.17.1p1/1). -/
def bitsOfDecimal (isPacked : Bool) (format : Format) (width : Nat) (x : Number) : Nat :=
  -- The combination field has five bits and what the exponent needs beside two of them.
  let exponentBits := width / 16 + 6
  let trailing := width - 1 - exponentBits - 3
  let groups := trailing / 10
  let sign (isNegative : Bool) : Nat := if isNegative then 2 ^ (width - 1) else 0
  match x with
  | .infinity s => sign s + 0b11110 * 2 ^ (width - 6)
  | .nan s isSignaling payload =>
    let payload := payload % 10 ^ (format.precision - 1)
    sign s + (if isSignaling then 0b111111 else 0b111110) * 2 ^ (width - 7) + (if isPacked then packAll groups payload else payload)
  | .finite s c q =>
    let biased := (q - format.leastQuantum).toNat
    if isPacked then
      let (first, rest) := (c / 1000 ^ groups, c % 1000 ^ groups)
      let (high, low) := (biased / 2 ^ (exponentBits - 2), biased % 2 ^ (exponentBits - 2))
      let combination := if first < 8 then high * 8 + first else 0b11000 + high * 2 + first % 2
      sign s + combination * 2 ^ (width - 6) + low * 2 ^ trailing + packAll groups rest
    else if c < 2 ^ (trailing + 3) then sign s + biased * 2 ^ (trailing + 3) + c
    else sign s + 0b11 * 2 ^ (width - 3) + biased * 2 ^ (trailing + 1) + (c - 2 ^ (trailing + 3))

def decimalOfBits (isPacked : Bool) (format : Format) (width : Nat) (bits : Nat) : Number :=
  let exponentBits := width / 16 + 6
  let trailing := width - 1 - exponentBits - 3
  let groups := trailing / 10
  let isNegative := bits / 2 ^ (width - 1) % 2 == 1
  let top := bits / 2 ^ (width - 6) % 32
  if top = 0b11110 then .infinity isNegative
  else if top = 0b11111 then
    let payload := bits % 2 ^ trailing
    .nan isNegative (bits / 2 ^ (width - 7) % 2 == 1) (if isPacked then unpackAll groups payload else if payload < 10 ^ (format.precision - 1) then payload else 0)
  else if isPacked then
    let (high, first) := if top / 8 = 3 then (top / 2 % 4, 8 + top % 2) else (top / 8, top % 8)
    let biased := high * 2 ^ (exponentBits - 2) + bits / 2 ^ trailing % 2 ^ (exponentBits - 2)
    .finite isNegative (first * 1000 ^ groups + unpackAll groups (bits % 2 ^ trailing)) (format.leastQuantum + biased)
  else
    let (biased, c) := if top / 8 = 3 then (bits / 2 ^ (trailing + 1) % 2 ^ exponentBits, 2 ^ (trailing + 3) + bits % 2 ^ (trailing + 1))
      else (bits / 2 ^ (trailing + 3) % 2 ^ exponentBits, bits % 2 ^ (trailing + 3))
    -- A coefficient that is too great stands for zero.
    .finite isNegative (if c < 10 ^ format.precision then c else 0) (format.leastQuantum + biased)

/-- The bits of a number in the interchange format of a width, and back; for a decimal one in one of its two encodings. -/
def encode (format : Format) (width : Nat) (isPacked : Bool) (x : Number) : Nat :=
  if format.base = 10 then bitsOfDecimal isPacked format width x else bitsOfBinary format false (width - format.precision) x
def decode (format : Format) (width : Nat) (isPacked : Bool) (bits : Nat) : Number :=
  if format.base = 10 then decimalOfBits isPacked format width bits else binaryOfBits format false (width - format.precision) bits

end IsoC.Floating
