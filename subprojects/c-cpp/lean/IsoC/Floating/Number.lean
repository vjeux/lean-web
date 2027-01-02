/-!
# Floating-point numbers, exactly

The model of C23 5.3.5.3.3, for every base and every format, and the operations of ISO/IEC 60559 that C binds its operators and functions to (C23 F.3): a result is the exact one, rounded once. Nothing here
is a number of the machine that runs it, so that the same function says what `float`, `long double` and `_Decimal128` do, and can be proved about.
-/

namespace IsoC.Floating

/-- The parameters of the model for a floating type: its base, its precision, and the least and the greatest exponent (C23 5.3.5.3.3p2/2). A number is ±0.f₁f₂…fₚ times the base to an exponent between these two (C23 5.3.5.3.3p3/2 to
5.3.5.3.3p3/4, 5.3.5.3.3p1/1, 5.3.5.3.4p7/2, 5.3.5.3.4p7/3). -/
structure Format where
  base : Nat
  precision : Nat
  least : Int
  greatest : Int
  /-- Whether there are numbers below the least normalized one that aren't zero (C23 5.3.5.3.3p5). -/
  hasSubnormals : Bool := true
deriving DecidableEq, Repr, Inhabited, Hashable

namespace Format

/-- The same number with a whole coefficient: the exponent of its last digit, at least and at most (C23 5.3.5.3.4p8/8). -/
def leastQuantum (format : Format) : Int := format.least - format.precision
/-- C23 5.3.5.3.4p8/7 -/
def greatestQuantum (format : Format) : Int := format.greatest - format.precision

/-- The interchange formats of ISO/IEC 60559, to which C23 F.2.1p1 binds `float` and `double`. -/
def binary16 : Format := ⟨2, 11, -13, 16, true⟩
def binary32 : Format := ⟨2, 24, -125, 128, true⟩
def binary64 : Format := ⟨2, 53, -1021, 1024, true⟩
def binary128 : Format := ⟨2, 113, -16381, 16384, true⟩
/-- A format of 80 bits that extends binary64, as x86's floating-point unit has it. -/
def extended80 : Format := ⟨2, 64, -16381, 16384, true⟩
/-- C23 5.3.5.3.4p6/6-11 -/
def decimal32 : Format := ⟨10, 7, -94, 97, true⟩
def decimal64 : Format := ⟨10, 16, -382, 385, true⟩
def decimal128 : Format := ⟨10, 34, -6142, 6145, true⟩

/-- The binary interchange format of so many bits: 16, 32, 64, or a multiple of 32 from 128 on (C23 H.2.2p1/3 to H.2.2p1/10, H.2.2p3/3). -/
def binary (width : Nat) : Option Format :=
  match width with
  | 16 => some binary16
  | 32 => some binary32
  | 64 => some binary64
  | _ =>
    if width < 128 || width % 32 != 0 then none
    else
      -- The width of the exponent is 4 log₂ k − 13, rounded to the nearest integer.
      let exponent := (Nat.log2 (width ^ 8) + 1) / 2 - 13
      some ⟨2, width - exponent, 3 - 2 ^ (exponent - 1), 2 ^ (exponent - 1), true⟩

/-- The decimal interchange format of so many bits: a multiple of 32 (C23 H.2.2p3, H.2.2p1/11 to H.2.2p1/18). -/
def decimal (width : Nat) : Option Format :=
  if width < 32 || width % 32 != 0 then none
  else
    let greatest : Int := 3 * 2 ^ (width / 16 + 3)
    some ⟨10, 9 * width / 32 - 2, 2 - greatest, greatest + 1, true⟩

/-- The width of a format, when it is an interchange format. -/
def width? (format : Format) : Option Nat := (16 :: (List.range 64).map fun i => 32 * (i + 1)).find? fun width => (if format.base = 2 then binary width else decimal width) = some format

/-- Whether ISO/IEC 60559 has a format with this base, precision and range: an interchange format, or one that extends its basic ones (C23 5.3.5.3.3p24/1, 5.3.5.3.3p24/2, 5.3.5.3.3p24/3). -/
def isOfIec60559 (format : Format) : Bool :=
  let isInterchange (of : Nat → Option Format) : Bool := (List.range 33).any fun i => (of (if i = 0 then 16 else 32 * i)).any fun own => { own with hasSubnormals := format.hasSubnormals } = format
  let extends_ (precision : Nat) (greatest : Int) : Bool := precision ≤ format.precision && greatest ≤ format.greatest && format.least ≤ 3 - greatest
  (format.base = 2 && (isInterchange binary || extends_ 32 1024 || extends_ 64 16384 || extends_ 128 65536)) || (format.base = 10 && (isInterchange decimal || extends_ 22 6145 || extends_ 40 24577))

end Format

/-- A value of a floating type: a number, or one of the other values that a type can have (C23 5.3.5.3.3p8/1, 5.3.5.3.3p8/2, 7.12.4.8p2/2, 7.12.4.8p2/3, 7.12.12.1p2/2). -/
inductive Number where
  /-- ± coefficient · base ^ quantum. Zeros have signs. In a binary format each number has one form, and in a decimal one these with the same value are distinguishable (C23 5.3.5.3.4p9/1, 5.3.5.3.4p9/2, 5.3.5.3.4p8/1 to 5.3.5.3.4p8/5). -/
  | finite (isNegative : Bool) (coefficient : Nat) (quantum : Int)
  | infinity (isNegative : Bool)
  /-- No number (C23 5.3.5.3.3p10/1). -/
  | nan (isNegative isSignaling : Bool) (payload : Nat)
deriving DecidableEq, Repr, Inhabited, Hashable

/-- How a result is rounded that can't be represented (C23 5.3.5.3.3p23). -/
inductive Direction where
  | toNearest
  | toNearestFromZero
  | towardZero
  | upward
  | downward
deriving DecidableEq, Repr, Inhabited, Hashable

/-- The floating-point exceptions of ISO/IEC 60559, which set a flag and go on (C23 F.8.1p2/2). -/
structure Exceptions where
  invalid : Bool := false
  divideByZero : Bool := false
  overflow : Bool := false
  underflow : Bool := false
  inexact : Bool := false
deriving DecidableEq, Repr, Inhabited, Hashable

/-- What two operations raise together. -/
def Exceptions.union (a b : Exceptions) : Exceptions :=
  ⟨a.invalid || b.invalid, a.divideByZero || b.divideByZero, a.overflow || b.overflow, a.underflow || b.underflow, a.inexact || b.inexact⟩

/-- Those of the first one that the second one doesn't have. -/
def Exceptions.without (a b : Exceptions) : Exceptions :=
  ⟨a.invalid && !b.invalid, a.divideByZero && !b.divideByZero, a.overflow && !b.overflow, a.underflow && !b.underflow, a.inexact && !b.inexact⟩

/-- All five of them (C23 7.6.1p6). -/
def Exceptions.all : Exceptions := ⟨true, true, true, true, true⟩

/-- Any of them, by a number below 32. -/
def Exceptions.ofBits (n : Nat) : Exceptions := ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3, n.testBit 4⟩

/-- What an operation takes from its surroundings beside its operands. -/
structure Mode where
  direction : Direction := .toNearest
  /-- Whether a result is tiny when it would be below the least normalized number before rounding, or after it (C23 F.10.1p10). -/
  isTinyBefore : Bool := false
  /-- The sign of the NaN that an operation makes of operands that are none. -/
  isNanNegative : Bool := false
deriving DecidableEq, Repr, Inhabited, Hashable

/-- How many digits a number has in a base; none for 0. -/
def digits (base : Nat) (n : Nat) : Nat :=
  if base = 2 then (if n = 0 then 0 else Nat.log2 n + 1)
  else
    let rec count (fuel n : Nat) : Nat :=
      match fuel with
      | 0 => 0
      | fuel + 1 => if n = 0 then 0 else count fuel (n / base) + 1
    count (Nat.log2 n + 2) n

/-- A number that isn't rounded yet: ± (coefficient + a part below one) · base ^ exponent, where that part is zero unless something is left. -/
structure Exact where
  isNegative : Bool
  coefficient : Nat
  exponent : Int
  hasMore : Bool := false
deriving Repr, Inhabited

namespace Number

/-- Whether it is a NaN of either kind (C23 5.3.5.3.3p7). -/
def isNan : Number → Bool
  | .nan .. => true
  | _ => false

/-- Whether it is a signaling NaN (C23 5.3.5.3.3p7). -/
def isSignaling : Number → Bool
  | .nan _ isSignaling _ => isSignaling
  | _ => false

/-- Whether it is an infinity. -/
def isInfinite : Number → Bool
  | .infinity _ => true
  | _ => false

/-- Whether it is a number, and neither an infinity nor a NaN. -/
def isFinite : Number → Bool
  | .finite .. => true
  | _ => false

/-- C23 5.3.5.3.3p7 -/
def isZero : Number → Bool
  | .finite _ 0 _ => true
  | _ => false

/-- The sign, which zeros and NaNs have too (C23 5.3.5.3.3p12). -/
def isNegative : Number → Bool
  | .finite own _ _ | .infinity own | .nan own _ _ => own

/-- C23 5.3.5.3.4p11/21 -/
def negate : Number → Number
  | .finite own c q => .finite (!own) c q
  | .infinity own => .infinity (!own)
  | .nan own s p => .nan (!own) s p

/-- The same with this sign. -/
def withSign (isNegative : Bool) : Number → Number
  | .finite _ c q => .finite isNegative c q
  | .infinity _ => .infinity isNegative
  | .nan _ s p => .nan isNegative s p

/-- The same NaN, quiet (C23 5.3.5.3.3p10/2). -/
def quiet : Number → Number
  | .nan own _ payload => .nan own false payload
  | own => own

/-- A zero of a format. A decimal one has the quantum exponent 0. -/
def zero (format : Format) (isNegative : Bool := false) : Number :=
  .finite isNegative 0 (if format.base = 2 then format.leastQuantum else 0)

/-- The greatest finite number (C23 5.3.5.3.3p32/5). -/
def greatest (format : Format) (isNegative : Bool := false) : Number :=
  .finite isNegative (format.base ^ format.precision - 1) format.greatestQuantum

end Number

/-- Whether a number is rounded away from zero, by what it loses: whether that is more than, just or less than half of a unit. -/
def Direction.isAway (direction : Direction) (isNegative isOdd isLost : Bool) (half : Ordering) : Bool :=
  isLost && match direction with
    | .toNearest => half == .gt || (half == .eq && isOdd)
    | .toNearestFromZero => half != .lt
    | .towardZero => false
    | .upward => !isNegative
    | .downward => isNegative

/-- What a result becomes that is too great: infinity, or the greatest finite number where the direction doesn't go that way (C23 7.12.2p5/3). -/
def Direction.overflowed (direction : Direction) (format : Format) (isNegative : Bool) : Number :=
  match direction, isNegative with
  | .towardZero, _ | .upward, true | .downward, false => .greatest format isNegative
  | _, _ => .infinity isNegative

/-- Round to a multiple of base ^ quantum: the new coefficient, and whether something was lost. -/
def roundTo (base : Nat) (direction : Direction) (own : Exact) (quantum : Int) : Nat × Bool :=
  if quantum ≤ own.exponent then (own.coefficient * base ^ (own.exponent - quantum).toNat, own.hasMore)
  else
    let unit := base ^ (quantum - own.exponent).toNat
    let (kept, lost) := (own.coefficient / unit, own.coefficient % unit)
    let isLost := lost != 0 || own.hasMore
    let half := match compare (2 * lost) unit with
      | .eq => if own.hasMore then .gt else .eq
      | other => other
    (if direction.isAway own.isNegative (kept % 2 == 1) isLost half then kept + 1 else kept, isLost)

/-- The form of an exact decimal number whose quantum is as near as possible to the preferred one (C23 5.3.5.3.4p9/5, 5.3.5.3.4p9/3). -/
def preferred (format : Format) (wanted : Int) (coefficient : Nat) (quantum : Int) : Nat × Int :=
  let rec up (fuel c : Nat) (q : Int) : Nat × Int :=
    match fuel with
    | 0 => (c, q)
    | fuel + 1 => if q < wanted && q < format.greatestQuantum && c % format.base == 0 then up fuel (c / format.base) (q + 1) else (c, q)
  let rec down (fuel c : Nat) (q : Int) : Nat × Int :=
    match fuel with
    | 0 => (c, q)
    | fuel + 1 =>
      if wanted < q && format.leastQuantum < q && c * format.base < format.base ^ format.precision then down fuel (c * format.base) (q - 1) else (c, q)
  if coefficient = 0 then (0, max format.leastQuantum (min format.greatestQuantum wanted))
  else if quantum < wanted then up (format.precision + 1) coefficient quantum
  else down (format.precision + 1) coefficient quantum

/-- A result in a format: the exact one, rounded once. `wanted` is the preferred quantum of a decimal result (C23 3.12p1/2, 5.3.5.3.3p16/5, 7.12.2p5/1, 7.12.2p6/1, 7.12.2p6/2, F.10.1p8). -/
def round (format : Format) (mode : Mode) (wanted : Int) (own : Exact) : Number × Exceptions :=
  let length := digits format.base own.coefficient
  if own.coefficient = 0 && !own.hasMore then
    if format.base = 2 then (.finite own.isNegative 0 format.leastQuantum, {})
    else (.finite own.isNegative 0 (preferred format wanted 0 0).2, {})
  else
    -- The last digit that fits, as if there were no least exponent, and with it.
    let free : Int := own.exponent + length - format.precision
    let quantum := max free format.leastQuantum
    let (coefficient, isInexact) := roundTo format.base mode.direction own quantum
    let limit := format.base ^ format.precision
    let (coefficient, quantum) := if coefficient = limit then (limit / format.base, quantum + 1) else (coefficient, quantum)
    if format.greatestQuantum < quantum then
      -- An exact decimal number can still have a greater coefficient with a lower quantum.
      (mode.direction.overflowed format own.isNegative, { overflow := true, inexact := true })
    else
      let isTiny := if mode.isTinyBefore then free < format.leastQuantum
        else
          free < format.leastQuantum &&
            let (whole, _) := roundTo format.base mode.direction own free
            !(whole = limit && free + 1 = format.leastQuantum)
      let flags : Exceptions := { underflow := isTiny && isInexact, inexact := isInexact }
      if coefficient != 0 && coefficient < limit / format.base && !format.hasSubnormals then
        (.finite own.isNegative 0 format.leastQuantum, { underflow := true, inexact := true })
      else if format.base = 2 then
        -- One form for each number: with all digits, or with the least exponent.
        let shift := min (format.precision - digits 2 coefficient) (quantum - format.leastQuantum).toNat
        (.finite own.isNegative (coefficient * 2 ^ shift) (quantum - shift), flags)
      else if isInexact then
        -- The least possible quantum (C23 5.3.5.3.4p9/6).
        let (c, q) := preferred format format.leastQuantum coefficient quantum
        (.finite own.isNegative c q, flags)
      else
        let (c, q) := preferred format wanted coefficient quantum
        (.finite own.isNegative c q, flags)

/-- The NaN that comes out of an operation: that of its first operand that is one, quiet, or a new one. An operand that signals raises invalid (C23 F.2.2p6, 5.3.5.3.3p10/2, F.2.2p4). -/
def propagate (mode : Mode) (operands : List Number) : Number × Exceptions :=
  let flags : Exceptions := { invalid := operands.any (·.isSignaling) }
  match operands.find? (·.isNan) with
  | some own => (own.quiet, flags)
  | none => (.nan mode.isNanNegative false 0, { flags with invalid := true })

/-- What an operation gives that has no result: a quiet NaN and the exception “invalid”. -/
def invalid (mode : Mode) : Number × Exceptions := propagate mode []

/-- The exact sum of two finite numbers, with a sign where it is zero: that of both, or the one that the direction gives (C23 F.9.3p2/10). -/
def exactSum (base : Nat) (direction : Direction) (a b : Exact) : Exact :=
  let least := min a.exponent b.exponent
  let value (own : Exact) : Int :=
    let size : Int := own.coefficient * base ^ (own.exponent - least).toNat
    if own.isNegative then -size else size
  let sum := value a + value b
  if sum = 0 then ⟨if a.isNegative = b.isNegative then a.isNegative else direction = .downward, 0, least, false⟩
  else ⟨sum < 0, sum.natAbs, least, false⟩

/-- C23 5.3.5.3.4p11/9, 5.3.5.3.4p11/10 -/
def add (format : Format) (mode : Mode) (x y : Number) : Number × Exceptions :=
  match x, y with
  | .finite s c q, .finite s' c' q' => round format mode (min q q') (exactSum format.base mode.direction ⟨s, c, q, false⟩ ⟨s', c', q', false⟩)
  | .infinity s, .infinity s' => if s = s' then (x, {}) else invalid mode
  | .infinity _, .finite .. => (x, {})
  | .finite .., .infinity _ => (y, {})
  | _, _ => propagate mode [x, y]

/-- A difference, as the sum with the other sign. -/
def subtract (format : Format) (mode : Mode) (x y : Number) : Number × Exceptions :=
  if y.isNan then propagate mode [x, y] else add format mode x y.negate

/-- C23 5.3.5.3.4p11/11 -/
def multiply (format : Format) (mode : Mode) (x y : Number) : Number × Exceptions :=
  let sign := x.isNegative != y.isNegative
  match x, y with
  | .finite _ c q, .finite _ c' q' => round format mode (q + q') ⟨sign, c * c', q + q', false⟩
  | .infinity _, .finite _ c _ | .finite _ c _, .infinity _ => if c = 0 then invalid mode else (.infinity sign, {})
  | .infinity _, .infinity _ => (.infinity sign, {})
  | _, _ => propagate mode [x, y]

/-- Whether a product is that of an infinity and a zero, and the summand a NaN, so that ISO/IEC 60559 leaves open whether the whole is invalid (C23 F.10.11.1p1/2). -/
def isOpenProduct (x y z : Number) : Bool := z.isNan && ((x.isInfinite && y.isZero) || (x.isZero && y.isInfinite))

/-- x times y plus z, rounded once (C23 7.12.14.1p2, 5.3.5.3.4p11/14, F.10.11.1p1/1, F.10.11.1p1/3, F.10.11.1p1/4). -/
def fusedMultiplyAdd (format : Format) (mode : Mode) (x y z : Number) : Number × Exceptions :=
  if x.isNan || y.isNan || z.isNan then
    propagate mode [x, y, z]
  else
    let sign := x.isNegative != y.isNegative
    match x, y with
    | .finite _ c q, .finite _ c' q' =>
      match z with
      | .finite s'' c'' q'' => round format mode (min (q + q') q'') (exactSum format.base mode.direction ⟨sign, c * c', q + q', false⟩ ⟨s'', c'', q'', false⟩)
      | _ => (z, {})
    | _, _ =>
      if x.isZero || y.isZero then invalid mode
      else if z = .infinity (!sign) then invalid mode
      else (.infinity sign, {})

/-- The quotient of two whole numbers that aren't zero, with so many digits that it can be rounded to a precision. -/
def exactQuotient (base precision : Nat) (isNegative : Bool) (a b : Nat) (exponent : Int) : Exact :=
  let more := precision + 2 + digits base b - digits base a
  let scaled := a * base ^ more
  ⟨isNegative, scaled / b, exponent - more, scaled % b != 0⟩

/-- C23 5.3.5.3.4p11/12 -/
def divide (format : Format) (mode : Mode) (x y : Number) : Number × Exceptions :=
  let sign := x.isNegative != y.isNegative
  match x, y with
  | .finite _ c q, .finite _ c' q' =>
    if c' = 0 then (if c = 0 then invalid mode else (.infinity sign, { divideByZero := true }))
    else if c = 0 then round format mode (q - q') ⟨sign, 0, 0, false⟩
    else round format mode (q - q') (exactQuotient format.base format.precision sign c c' (q - q'))
  | .infinity _, .finite .. => (.infinity sign, {})
  | .finite .., .infinity _ => (if format.base = 2 then .zero format sign else .finite sign 0 format.leastQuantum, {})
  | .infinity _, .infinity _ => invalid mode
  | _, _ => propagate mode [x, y]

/-- The greatest whole number whose square isn't greater. -/
def rootOf (n : Nat) : Nat :=
  let rec go (fuel low high : Nat) : Nat :=
    match fuel with
    | 0 => low
    | fuel + 1 =>
      if high ≤ low + 1 then low
      else
        let middle := (low + high) / 2
        if middle * middle ≤ n then go fuel middle high else go fuel low middle
  let bits := Nat.log2 n + 1
  go (bits + 2) 0 (2 ^ (bits / 2 + 1))

/-- C23 5.3.5.3.4p11/13, F.10.5.10p1/1 to F.10.5.10p1/3, F.10.5.10p2 -/
def squareRoot (format : Format) (mode : Mode) (x : Number) : Number × Exceptions :=
  match x with
  | .finite s c q =>
    let half : Int := q.fdiv 2
    if c = 0 then round format mode half ⟨s, 0, 0, false⟩
    else if s then invalid mode
    else
      -- An even exponent, and twice as many digits as the result needs.
      let (c, q) := if q % 2 = 0 then (c, q) else (c * format.base, q - 1)
      let more := format.precision + 2 - digits format.base c / 2
      let scaled := c * format.base ^ (2 * more)
      let root := rootOf scaled
      round format mode half ⟨false, root, q / 2 - more, root * root != scaled⟩
  | .infinity s => if s then invalid mode else (x, {})
  | .nan .. => propagate mode [x]

/-- Which of two numbers is the less one; none where one is a NaN (C23 7.12.18.1p1/3, 6.5.9p4/2, 6.5.10p5/2, 7.12.18.1p1/1, 7.12.18.1p1/2, 7.12.18.1p1/4). -/
def compareNumbers (base : Nat) (x y : Number) : Option Ordering :=
  match x, y with
  | .nan .., _ | _, .nan .. => none
  | .infinity s, .infinity s' => some (if s = s' then .eq else if s then .lt else .gt)
  | .infinity s, _ => some (if s then .lt else .gt)
  | _, .infinity s => some (if s then .gt else .lt)
  | .finite s c q, .finite s' c' q' =>
    let least := min q q'
    let value (isNegative : Bool) (c : Nat) (q : Int) : Int :=
      let size : Int := c * base ^ (q - least).toNat
      if isNegative then -size else size
    some (compare (value s c q) (value s' c' q'))

/-- A number of another base as a fraction: numerator and denominator. -/
def fraction (base c : Nat) (q : Int) : Nat × Nat :=
  if 0 ≤ q then (c * base ^ q.toNat, 1) else (c, base ^ (-q).toNat)

/-- The quotient of two whole numbers in a base, with enough digits to round it: exact when nothing is left. -/
def ofFraction (base precision : Nat) (isNegative : Bool) (numerator denominator : Nat) : Exact :=
  if numerator = 0 then ⟨isNegative, 0, 0, false⟩
  else
    -- By the length of both in bits: so many digits more than there are make it long enough.
    let more := precision + 2 + digits base denominator - digits base numerator
    let scaled := numerator * base ^ more
    ⟨isNegative, scaled / denominator, -more, scaled % denominator != 0⟩

/-- A number of one format in another one (C23 6.3.2.5, F.3p18, 5.3.5.3.4p11/16 to 5.3.5.3.4p11/18, 6.3.2.5p1, 6.3.2.5p3, F.3p1/44, F.3p15/1, F.3p15/2). -/
def convert (from_ to : Format) (mode : Mode) (x : Number) : Number × Exceptions :=
  match x with
  | .finite s c q =>
    if from_.base = to.base then round to mode q ⟨s, c, q, false⟩
    else if c = 0 then (.zero to s, {})
    else
      let (numerator, denominator) := fraction from_.base c q
      round to mode 0 (ofFraction to.base to.precision s numerator denominator)
  | .infinity _ => (x, {})
  | .nan .. => propagate mode [x]

/-- C23 6.3.2.4p3, 6.3.2.4p4/1, 6.3.2.4p4/2, 5.3.5.3.4p11/15 -/
def ofInteger (format : Format) (mode : Mode) (n : Int) : Number × Exceptions :=
  round format mode 0 ⟨n < 0, n.natAbs, 0, false⟩

/-- The integer that a finite number is when what stands behind the point is rounded away, and whether there was something. -/
def toInteger (base : Nat) (direction : Direction) (isNegative : Bool) (c : Nat) (q : Int) : Int × Bool :=
  let (whole, isInexact) := roundTo base direction ⟨isNegative, c, q, false⟩ (max q 0)
  let whole : Int := whole * base ^ q.toNat
  (if isNegative then -whole else whole, isInexact)

/-- An integral value in the same format (C23 7.12.10, 5.3.5.3.4p11/1). -/
def toIntegral (format : Format) (mode : Mode) (direction : Direction) (x : Number) : Number × Bool × Exceptions :=
  match x with
  | .finite s c q =>
    if 0 ≤ q then (x, false, {})
    else
      let (whole, isInexact) := roundTo format.base direction ⟨s, c, q, false⟩ 0
      let (own, flags) := round format mode 0 ⟨s, whole, 0, false⟩
      (own, isInexact, flags)
  | .infinity _ => (x, false, {})
  | .nan .. =>
    let (own, flags) := propagate mode [x]
    (own, false, flags)

/-- x − n·y for a whole number n, which is the one nearest to x/y and even where two are, or x/y without what is behind its point; and n (C23 5.3.5.3.4p11/3, 5.3.5.3.4p11/28). -/
def remainder (format : Format) (mode : Mode) (isNearest : Bool) (x y : Number) : Number × Int × Exceptions :=
  match x, y with
  | .finite s c q, .finite s' c' q' =>
    if c' = 0 then
      let (own, flags) := invalid mode
      (own, 0, flags)
    else
      let least := min q q'
      let (a, b) := (c * format.base ^ (q - least).toNat, c' * format.base ^ (q' - least).toNat)
      let (n, rest) := (a / b, a % b)
      let isUp := isNearest && (b < 2 * rest || (2 * rest = b && n % 2 = 1))
      let (n, rest) : Nat × Int := if isUp then (n + 1, rest - b) else (n, rest)
      let isNegative := if rest = 0 then s else s != (rest < 0)
      let (own, flags) := round format mode least ⟨isNegative, rest.natAbs, least, false⟩
      (own, if s = s' then n else -n, flags)
  | .finite .., .infinity _ => (x, 0, {})
  | .infinity _, .finite .. | .infinity _, .infinity _ =>
    let (own, flags) := invalid mode
    (own, 0, flags)
  | _, _ =>
    let (own, flags) := propagate mode [x, y]
    (own, 0, flags)

/-- The least number of a format that is greater (C23 7.12.12.5p2, 5.3.5.3.4p11/2). -/
def nextUp (format : Format) (x : Number) : Number :=
  match x with
  | .nan .. => x.quiet
  | .infinity false => x
  | .infinity true => .greatest format true
  | .finite s c q =>
    if c = 0 then .finite false 1 format.leastQuantum
    else
      -- With as many digits as there can be, the next one differs by one in the last.
      let (c, q) := preferred format format.leastQuantum c q
      if s then
        if c = format.base ^ (format.precision - 1) && format.leastQuantum < q then .finite true (c * format.base - 1) (q - 1)
        else if c = 1 then .finite true 0 format.leastQuantum
        else .finite true (c - 1) q
      else if c + 1 = format.base ^ format.precision then
        if q = format.greatestQuantum then .infinity false else .finite false (format.base ^ (format.precision - 1)) (q + 1)
      else .finite false (c + 1) q

/-- The next number below this one, by the one above with the other signs. -/
def nextDown (format : Format) (x : Number) : Number :=
  if x.isNan then x.quiet else (nextUp format x.negate).negate

/-- What was wrong with an argument, by which an implementation says so (C23 7.12.2p2, 7.12.2p3). That a result is too great or too small its exceptions say. -/
inductive Trouble where
  | none
  | domain
  | pole
deriving DecidableEq, Repr, Inhabited

/-- What a function of <math.h> gives: a number, the exceptions, and which kind of error that is (C23 7.12.2). -/
structure Answer where
  value : Number
  flags : Exceptions := {}
  trouble : Trouble := .none
deriving DecidableEq, Repr, Inhabited

end IsoC.Floating
