import IsoC.Floating.Interval

/-!
# The functions of a real number

What the functions of <math.h> are for any real argument: the value for a number that has one in the format, its rounding for every other one, and what ISO/IEC 60559 says for zeros, infinities and NaNs (C23 F.10). Each is correctly rounded: how much worse
an implementation may be is no matter of this file.
-/

namespace IsoC.Floating

namespace Elementary

/-- Where a function works: the format of its argument and of its result, and how it is rounded. -/
structure Place where
  format : Format
  mode : Mode

variable (at_ : Place)

/-- C23 7.12.2p5/2 -/
def exactly (x : Number) : Answer := ⟨x, {}, .none⟩

/-- What one of the basic operations gives. -/
def rounded (own : Number × Exceptions) : Answer := ⟨own.1, own.2, .none⟩

/-- A whole number, or a fraction, in the format. -/
def ratio (isNegative : Bool) (numerator denominator : Nat) : Answer :=
  rounded (round at_.format at_.mode 0 (ofFraction at_.format.base at_.format.precision isNegative numerator denominator))

/-- An integer, rounded. -/
def whole (n : Int) : Answer := ratio at_ (n < 0) n.natAbs 1

/-- C23 7.12.2p2/4, 7.12.2p2/1 -/
def domainError : Answer := let (x, flags) := invalid at_.mode; ⟨x, flags, .domain⟩

/-- C23 7.12.2p3/3, 7.12.2p3/1 -/
def poleError (isNegative : Bool) : Answer := ⟨.infinity isNegative, { divideByZero := true }, .pole⟩

/-- A NaN among the arguments (C23 F.10.1p14, F.10.1p17). -/
def ofNan (arguments : List Number) : Answer := rounded (propagate at_.mode arguments)

/-- A number that isn't one of the format. -/
def real (bounds : Nat → Bounds) (rounds : Nat := 8) : Answer := rounded (settled at_.format at_.mode bounds rounds)

/-- A little more or less than a number (`besides`). -/
def near (x : Number) (isLess : Bool) : Answer := rounded (besides at_.format at_.mode x isLess)

/-- The fraction that a finite number is, without its sign. -/
def parts (x : Number) : Nat × Nat :=
  match x with
  | .finite _ c q => fraction at_.format.base c q
  | _ => (0, 1)

/-- The exponent of 2 that a fraction has, or one more or less. -/
def size (own : Nat × Nat) : Int := (Nat.log2 own.1 : Int) - Nat.log2 own.2

/-- Whether a number is so near to zero that the square of it is no matter beside 1. -/
def isTiny (x : Nat × Nat) : Bool := size x < -((if at_.format.base = 2 then at_.format.precision else 4 * at_.format.precision) + 8 : Int)

/-- The number 1 with all digits of its format. -/
def one : Number := .finite false (if at_.format.base = 2 then 2 ^ (at_.format.precision - 1) else 1) (if at_.format.base = 2 then 1 - at_.format.precision else 0)

/-! ## Bounds that are good for very small numbers, too -/

/-- A fraction with about so many digits. -/
def ofParts (n : Nat) (own : Nat × Nat) : Bounds :=
  let shift : Int := n - size own + 2
  if 0 ≤ shift then ⟨.ofRatio shift.toNat own.1 own.2, -shift⟩ else ⟨.ofRatio 0 own.1 (own.2 * 2 ^ (-shift).toNat), -shift⟩

/-- The product of two bounds. -/
def times (n : Nat) (a b : Bounds) : Bounds := ⟨a.interval.mul n b.interval, a.exponent + b.exponent + n⟩

/-- A quotient of two that are above zero. -/
def quotient (n : Nat) (a b : Bounds) : Bounds := ⟨a.interval.div n b.interval, a.exponent - b.exponent - n⟩

/-- Bounds with the other sign, or as they are. -/
def negative (isNegative : Bool) (own : Bounds) : Bounds := if isNegative then { own with interval := own.interval.neg } else own

/-- In units of 2⁻ⁿ. -/
def fixed (n : Nat) (own : Bounds) : Interval :=
  let shift := own.exponent + n
  if 0 ≤ shift then own.interval.raise shift.toNat else own.interval.lower (-shift).toNat

/-- A number that is nearly `x` times a constant, as `x` is tiny. -/
def tiny (x : Number) (constant : Nat → Interval) : Answer :=
  let own := parts at_ x
  let less := -size own
  real at_ fun n => negative x.isNegative (times n (ofParts n own) (.of n ((constant n).widen (2 ^ (n - min n (2 * less - 8).toNat)))))

/-! ## Powers of a fixed base -/

/-- The bases of the exponential functions and of the logarithms (C23 7.12.7). -/
inductive Base where
  | e
  | two
  | ten
deriving DecidableEq, Repr, Inhabited

/-- Its logarithm. -/
def Base.log (base : Base) (n : Nat) : Interval :=
  match base with
  | .e => .ofInt n 1
  | .two => .ln2 n
  | .ten => .log n 10 1

/-- A value far beyond every format. Its bounds are far from zero, too, so that one less of them is still such a value. -/
def far (isSmall : Bool) : Bounds := ⟨⟨2 ^ 64, 3 * 2 ^ 64⟩, if isSmall then -(2 ^ 26) else 2 ^ 26⟩

/-- base ^ x for x ≠ 0. -/
def powerOf (base : Base) (isNegative : Bool) (x : Nat × Nat) (n : Nat) : Bounds :=
  if 24 ≤ size x then far isNegative
  else
    .exp n fun w =>
      let own := (Interval.ofRatio (w + 30) x.1 x.2).mul (w + 30) (base.log (w + 30)) |>.lower 30
      if isNegative then own.neg else own

/-- One less, for something above zero. -/
def minusOne (n : Nat) (own : Bounds) : Bounds :=
  if 0 < own.exponent then { own with interval := ⟨own.interval.lo - 1, own.interval.hi⟩ }
  else
    let w := max (2 * n) (if own.exponent < -(4 * n : Int) then 2 * n else own.exponent.natAbs)
    let fine := fixed w own
    .of w (fine - .ofInt w 1)

/-- C23 F.10.4.1 to F.10.4.6, 7.12.7.1p2, 7.12.7.1p3, 7.12.7.2p2, 7.12.7.2p3, 7.12.7.3p2/1, 7.12.7.3p2/2, 7.12.7.3p3, 7.12.7.4p2, 7.12.7.4p3, 7.12.7.5p2/1, 7.12.7.5p2/2, 7.12.7.5p3, 7.12.7.6p2/1, 7.12.7.6p2/2, 7.12.7.6p3, F.10.4.1p1/1 to
F.10.4.1p1/3, F.10.4.2p1/1 to F.10.4.2p1/3, F.10.4.3p1/1 to F.10.4.3p1/3, F.10.4.4p1/1 to F.10.4.4p1/3, F.10.4.5p1/1 to F.10.4.5p1/3, F.10.4.6p1/1 to F.10.4.6p1/3 -/
def exp (base : Base) (isMinusOne : Bool) (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity false => exactly x
  | .infinity true => if isMinusOne then whole at_ (-1) else exactly (.zero at_.format)
  | .finite s c _ =>
    if c = 0 then (if isMinusOne then exactly (.zero at_.format s) else exactly (one at_))
    else
      let own := parts at_ x
      if isTiny at_ own then
        if !isMinusOne then near at_ (one at_) s
        else if base = .e then near at_ x s
        else tiny at_ x base.log
      else
        -- A whole power of 2 or 10 is a fraction.
        let isWhole := own.1 % own.2 = 0 && size own < 15 && base ≠ .e
        if isWhole then
          let power := (if base = .two then 2 else 10) ^ (own.1 / own.2)
          let (a, b) := if s then (1, power) else (power, 1)
          if isMinusOne then ratio at_ s (if s then b - a else a - b) b else ratio at_ false a b
        else if isMinusOne then real at_ fun n => minusOne n (powerOf base s own n)
        else real at_ (powerOf base s own)

/-! ## Logarithms -/

/-- The power of a base that a fraction is, if it is one. -/
def powerIn (base : Nat) (own : Nat × Nat) : Option Int :=
  let guess (a b : Nat) : Option Nat :=
    -- As long as it can be: one digit of the base after the other.
    let rec go : Nat → Nat → Nat → Option Nat
      | 0, _, _ => none
      | fuel + 1, left, count => if left = b then some count else if left % base = 0 && b < left then go fuel (left / base) (count + 1) else none
    go (Nat.log2 a + 2) a 0
  match guess own.1 own.2 with
  | some n => some n
  | none => (guess own.2 own.1).map fun n => -(n : Int)

/-- The logarithm of a fraction that isn't 1. -/
def logOf (base : Base) (own : Nat × Nat) : Answer :=
  let exact? := match base with
    | .e => none
    | .two => powerIn 2 own
    | .ten => powerIn 10 own
  match exact? with
  | some n => whole at_ n
  | none => real at_ fun n => .of n (if base = .e then .log n own.1 own.2 else (Interval.log (n + 4) own.1 own.2).div (n + 4) (base.log (n + 4)) |>.lower 4)

/-- C23 F.10.4.11, F.10.4.12 and F.10.4.15, 7.12.7.11p2/1, 7.12.7.11p2/2, 7.12.7.11p3, 7.12.7.12p2/1, 7.12.7.12p2/2, 7.12.7.12p3, 7.12.7.15p2/1, 7.12.7.15p2/2, 7.12.7.15p3, F.10.4.11p1/1 to F.10.4.11p1/4, F.10.4.12p1/1 to F.10.4.12p1/4,
F.10.4.15p1/1 to F.10.4.15p1/4 -/
def log (base : Base) (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity false => exactly x
  | .infinity true => domainError at_
  | .finite s c _ =>
    if c = 0 then poleError true
    else if s then domainError at_
    else
      let own := parts at_ x
      if own.1 = own.2 then exactly (.zero at_.format) else logOf at_ base own

/-- The logarithm of 1 + x (C23 F.10.4.13, F.10.4.14 and F.10.4.16, 7.12.7.13p2/1 to 7.12.7.13p2/4, 7.12.7.13p3, 7.12.7.14p2/1 to 7.12.7.14p2/5, 7.12.7.14p3, 7.12.7.16p2/1 to 7.12.7.16p2/4, 7.12.7.16p3, F.10.4.13p1/1 to F.10.4.13p1/4,
F.10.4.14p1/1 to F.10.4.14p1/5, F.10.4.16p1/1 to F.10.4.16p1/4). -/
def logp1 (base : Base) (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity false => exactly x
  | .infinity true => domainError at_
  | .finite s c _ =>
    let own := parts at_ x
    if c = 0 then exactly (.zero at_.format s)
    else if s && own.1 = own.2 then poleError true
    else if s && own.2 < own.1 then domainError at_
    else if isTiny at_ own then (if base = .e then near at_ x (!s) else tiny at_ x fun n => (Interval.ofInt n 1).div n (base.log n))
    else logOf at_ base (if s then own.2 - own.1 else own.2 + own.1, own.2)

/-! ## Angles -/

/-- C23 F.10.2.6, 7.12.5.6p2/1, 7.12.5.6p2/2, 7.12.5.6p3, F.10.2.6p1/1, F.10.2.6p1/2 -/
def sin (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity _ => domainError at_
  | .finite s c _ =>
    let own := parts at_ x
    if c = 0 then exactly (.zero at_.format s)
    else if isTiny at_ own then near at_ x true
    else real at_ fun n => negative s (.of n (Interval.sinCosOf n own.1 own.2).1)

/-- C23 F.10.2.5, 7.12.5.5p2, 7.12.5.5p3, F.10.2.5p1/1, F.10.2.5p1/2 -/
def cos (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity _ => domainError at_
  | .finite _ c _ =>
    let own := parts at_ x
    if c = 0 then exactly (one at_)
    else if isTiny at_ own then near at_ (one at_) true
    else real at_ fun n => .of n (Interval.sinCosOf n own.1 own.2).2

/-- The quotient of a sine and a cosine, which can have any sign. -/
def slope (n : Nat) (own : Interval × Interval) : Interval := own.1.div n own.2

/-- C23 F.10.2.7, 7.12.5.7p2/1, 7.12.5.7p2/2, 7.12.5.7p3, F.10.2.7p1/1, F.10.2.7p1/2 -/
def tan (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity _ => domainError at_
  | .finite s c _ =>
    let own := parts at_ x
    if c = 0 then exactly (.zero at_.format s)
    else if isTiny at_ own then near at_ x false
    else real at_ fun n => negative s (.of n (slope n (Interval.sinCosOf n own.1 own.2)))

/-- How many quarters of a half turn a fraction is, if it is a whole number of them. -/
def quartersOf (own : Nat × Nat) : Option Nat := if 4 * own.1 % own.2 = 0 then some (4 * own.1 / own.2) else none

/-- C23 F.10.2.13, 7.12.5.13p2/1, 7.12.5.13p2/2, 7.12.5.13p3, F.10.2.13p1/1 to F.10.2.13p1/3 -/
def sinpi (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity _ => domainError at_
  | .finite s c _ =>
    let own := parts at_ x
    if c = 0 then exactly (.zero at_.format s)
    else
      match (quartersOf own).map (· % 8) with
      | some 0 | some 4 => exactly (.zero at_.format s)
      | some 2 => whole at_ (if s then -1 else 1)
      | some 6 => whole at_ (if s then 1 else -1)
      | _ => if isTiny at_ own then tiny at_ x Interval.pi else real at_ fun n => negative s (.of n (Interval.sinCosPi n own.1 own.2).1)

/-- C23 F.10.2.12, 7.12.5.12p2, 7.12.5.12p3, F.10.2.12p1/1 to F.10.2.12p1/3 -/
def cospi (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity _ => domainError at_
  | .finite _ c _ =>
    let own := parts at_ x
    if c = 0 then exactly (one at_)
    else
      match (quartersOf own).map (· % 8) with
      | some 0 => whole at_ 1
      | some 4 => whole at_ (-1)
      | some 2 | some 6 => exactly (.zero at_.format)
      | _ => if isTiny at_ own then near at_ (one at_) true else real at_ fun n => .of n (Interval.sinCosPi n own.1 own.2).2

/-- C23 F.10.2.14, 7.12.5.14p2/1 to 7.12.5.14p2/3, 7.12.5.14p3, F.10.2.14p1/1 to F.10.2.14p1/6 -/
def tanpi (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity _ => domainError at_
  | .finite s c _ =>
    let own := parts at_ x
    if c = 0 then exactly (.zero at_.format s)
    else
      match (quartersOf own).map (· % 8) with
      -- For an even number the sign is that of it, and for an odd one the other one.
      | some 0 => exactly (.zero at_.format s)
      | some 4 => exactly (.zero at_.format (!s))
      | some 2 => poleError s
      | some 6 => poleError (!s)
      | some 1 | some 5 => whole at_ (if s then -1 else 1)
      | some 3 | some 7 => whole at_ (if s then 1 else -1)
      | _ => if isTiny at_ own then tiny at_ x Interval.pi else real at_ fun n => negative s (.of n (slope n (Interval.sinCosPi n own.1 own.2)))

/-- An angle, or what it is of a half turn. -/
def angle (isOfPi : Bool) (own : Nat → Interval) (n : Nat) : Interval :=
  if isOfPi then ((own (n + 4)).div (n + 4) (.pi (n + 4))).lower 4 else own n

/-- C23 F.10.2.2 and F.10.2.9, 7.12.5.2p2/1, 7.12.5.2p2/2, 7.12.5.2p3, 7.12.5.9p2/1 to 7.12.5.9p2/3, 7.12.5.9p3, F.10.2.2p1/1, F.10.2.2p1/2, F.10.2.9p1/1, F.10.2.9p1/2 -/
def asin (isOfPi : Bool) (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity _ => domainError at_
  | .finite s c _ =>
    let own := parts at_ x
    if c = 0 then exactly (.zero at_.format s)
    else if own.2 < own.1 then domainError at_
    else if own.1 = own.2 then (if isOfPi then ratio at_ s 1 2 else real at_ fun n => negative s (.of n ((Interval.pi n).over 2)))
    else if isTiny at_ own then (if isOfPi then tiny at_ x fun n => (Interval.ofInt n 1).div n (.pi n) else near at_ x false)
    else
      let squares := (own.1 * own.1, own.2 * own.2 - own.1 * own.1)
      real at_ fun n => negative s (.of n (angle isOfPi (fun n => .atan n ((Interval.ofRatio (2 * n) squares.1 squares.2).sqrt (2 * n) |>.lower n)) n))

/-- C23 F.10.2.1 and F.10.2.8, 7.12.5.1p2, 7.12.5.1p3, 7.12.5.8p2/1, 7.12.5.8p2/2, 7.12.5.8p3, F.10.2.1p1/1, F.10.2.1p1/2, F.10.2.8p1/1, F.10.2.8p1/2 -/
def acos (isOfPi : Bool) (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity _ => domainError at_
  | .finite s c _ =>
    let own := parts at_ x
    if own.2 < own.1 then domainError at_
    else if c ≠ 0 && own.1 = own.2 then (if !s then exactly (.zero at_.format) else if isOfPi then whole at_ 1 else real at_ fun n => .of n (.pi n))
    else if c = 0 && isOfPi then ratio at_ false 1 2
    else
      -- Twice the angle whose tangent is the root of (1 − x)/(1 + x).
      let (a, b) := if s then (own.2 + own.1, own.2 - own.1) else (own.2 - own.1, own.2 + own.1)
      real at_ fun n => .of n (angle isOfPi (fun n => (Interval.atan (n + 1) ((Interval.ofRatio (2 * n + 2) a b).sqrt (2 * n + 2) |>.lower (n + 1))).times 2 |>.lower 1) n)

/-- C23 F.10.2.3 and F.10.2.10, 7.12.5.3p2, 7.12.5.3p3, 7.12.5.10p2/1, 7.12.5.10p2/2, 7.12.5.10p3, F.10.2.3p1/1, F.10.2.3p1/2, F.10.2.10p1/1, F.10.2.10p1/2 -/
def atan (isOfPi : Bool) (x : Number) : Answer :=
  let half (s : Bool) : Answer := if isOfPi then ratio at_ s 1 2 else real at_ fun n => negative s (.of n ((Interval.pi n).over 2))
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity s => half s
  | .finite s c _ =>
    let own := parts at_ x
    if c = 0 then exactly (.zero at_.format s)
    else if isOfPi && own.1 = own.2 then ratio at_ s 1 4
    else if isTiny at_ own then (if isOfPi then tiny at_ x fun n => (Interval.ofInt n 1).div n (.pi n) else near at_ x true)
    else real at_ fun n => negative s (.of n (angle isOfPi (fun n => .atan n (.ofRatio n own.1 own.2)) n))

/-- So many eighths of a whole turn with a sign. -/
def eighths (isOfPi : Bool) (s : Bool) (count : Nat) : Answer :=
  if count = 0 then exactly (.zero at_.format s)
  else if isOfPi then ratio at_ s count 4
  else real at_ fun n => negative s (.of n (((Interval.pi n).times count).over 4))

/-- The angle of a point (C23 F.10.2.4 and F.10.2.11, 7.12.5.4p2/1 to 7.12.5.4p2/3, 7.12.5.4p3, 7.12.5.11p2/1 to 7.12.5.11p2/4, 7.12.5.11p3, F.10.2.4p1/1 to F.10.2.4p1/11, F.10.2.11p1/1 to F.10.2.11p1/11). -/
def atan2 (isOfPi : Bool) (y x : Number) : Answer :=
  let s := y.isNegative
  match y, x with
  | .nan .., _ | _, .nan .. => ofNan at_ [y, x]
  | .infinity _, .infinity s' => eighths at_ isOfPi s (if s' then 3 else 1)
  | .infinity _, _ => eighths at_ isOfPi s 2
  | .finite .., .infinity s' => eighths at_ isOfPi s (if s' then 4 else 0)
  | .finite _ c _, .finite s' c' _ =>
    if c = 0 then eighths at_ isOfPi s (if s' then 4 else 0)
    else if c' = 0 then eighths at_ isOfPi s 2
    else
      let (a, b) := (parts at_ y, parts at_ x)
      let own := (a.1 * b.2, a.2 * b.1)
      if own.1 = own.2 then eighths at_ isOfPi s (if s' then 3 else 1)
      else if s' then real at_ fun n => negative s (.of n (angle isOfPi (fun n => .pi n - .atan n (.ofRatio n own.1 own.2)) n))
      else if isTiny at_ own then
        -- The quotient, or a little less.
        real at_ fun n =>
          let quotient := ofParts (2 * n) own
          let quotient := { quotient with interval := ⟨quotient.interval.lo - 2 ^ (n - 8), quotient.interval.hi⟩ }
          negative s (if isOfPi then Elementary.quotient n quotient (.of n (.pi n)) else quotient)
      else real at_ fun n => negative s (.of n (angle isOfPi (fun n => .atan n (.ofRatio n own.1 own.2)) n))

/-! ## Hyperbolic functions -/

/-- eˣ and e⁻ˣ in units of 2⁻ⁿ, for x above zero. -/
def both (n : Nat) (x : Nat × Nat) : Interval × Interval :=
  (fixed n (powerOf .e false x n), fixed n (powerOf .e true x n))

/-- Whether e⁻²ˣ is less than every format can tell beside 1. -/
def isLarge (x : Nat × Nat) : Bool := (4 * at_.format.precision + 8) * x.2 < x.1

/-- C23 F.10.3.5, 7.12.6.5p2, 7.12.6.5p3, F.10.3.5p1/1, F.10.3.5p1/2 -/
def sinh (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity _ => exactly x
  | .finite s c _ =>
    let own := parts at_ x
    if c = 0 then exactly (.zero at_.format s)
    else if isTiny at_ own then near at_ x false
    else if isLarge at_ own then
      real at_ fun n =>
        let whole := powerOf .e false own n
        negative s ⟨⟨whole.interval.lo - 1, whole.interval.hi⟩, whole.exponent - 1⟩
    else real at_ fun n => let (up, down) := both n own; negative s ⟨up - down, -n - 1⟩

/-- C23 F.10.3.4, 7.12.6.4p2, 7.12.6.4p3, F.10.3.4p1/1, F.10.3.4p1/2 -/
def cosh (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity _ => exactly (.infinity false)
  | .finite _ c _ =>
    let own := parts at_ x
    if c = 0 then exactly (one at_)
    else if isTiny at_ own then near at_ (one at_) false
    else if isLarge at_ own then
      real at_ fun n =>
        let whole := powerOf .e false own n
        ⟨⟨whole.interval.lo, whole.interval.hi + 1⟩, whole.exponent - 1⟩
    else real at_ fun n => let (up, down) := both n own; ⟨up + down, -n - 1⟩

/-- C23 F.10.3.6, 7.12.6.6p2, 7.12.6.6p3, F.10.3.6p1/1, F.10.3.6p1/2 -/
def tanh (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity s => whole at_ (if s then -1 else 1)
  | .finite s c _ =>
    let own := parts at_ x
    if c = 0 then exactly (.zero at_.format s)
    else if isTiny at_ own then near at_ x true
    else if isLarge at_ own then near at_ ((one at_).withSign s) true
    else real at_ fun n => let (up, down) := both n own; negative s (.of n ((up - down).div n (up + down)))

/-- C23 F.10.3.2, 7.12.6.2p2, 7.12.6.2p3, F.10.3.2p1/1, F.10.3.2p1/2 -/
def asinh (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity _ => exactly x
  | .finite s c _ =>
    let own := parts at_ x
    if c = 0 then exactly (.zero at_.format s)
    else if isTiny at_ own then near at_ x true
    else
      real at_ fun n =>
        let root := (Interval.ofRatio (2 * n) (own.1 * own.1 + own.2 * own.2) (own.2 * own.2)).sqrt (2 * n) |>.lower n
        negative s (.of n (.logOf n (.ofRatio n own.1 own.2 + root)))

/-- C23 F.10.3.1, 7.12.6.1p2, 7.12.6.1p3, F.10.3.1p1/1 to F.10.3.1p1/3 -/
def acosh (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity false => exactly x
  | .infinity true => domainError at_
  | .finite s _ _ =>
    let own := parts at_ x
    if s || own.1 < own.2 then domainError at_
    else if own.1 = own.2 then exactly (.zero at_.format)
    else
      real at_ fun n =>
        let root := (Interval.ofRatio (2 * n) (own.1 * own.1 - own.2 * own.2) (own.2 * own.2)).sqrt (2 * n) |>.lower n
        .of n (.logOf n (.ofRatio n own.1 own.2 + root))

/-- C23 F.10.3.3, 7.12.6.3p2/1 to 7.12.6.3p2/3, 7.12.6.3p3, F.10.3.3p1/1 to F.10.3.3p1/3 -/
def atanh (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity _ => domainError at_
  | .finite s c _ =>
    let own := parts at_ x
    if c = 0 then exactly (.zero at_.format s)
    else if own.1 = own.2 then poleError s
    else if own.2 < own.1 then domainError at_
    else if isTiny at_ own then near at_ x false
    else real at_ fun n => negative s ⟨.log n (own.2 + own.1) (own.2 - own.1), -n - 1⟩

/-! ## Powers and roots -/

/-- The root of a whole number, if it is a whole number: bit by bit. -/
def rootExactly (k n : Nat) : Option Nat :=
  if n ≤ 1 then some n
  else if Nat.log2 n < k then none
  else
    let rec go : Nat → Nat → Nat → Nat
      | 0, low, _ => low
      | fuel + 1, low, high =>
        if high ≤ low + 1 then low
        else
          let middle := (low + high) / 2
          if middle ^ k ≤ n then go fuel middle high else go fuel low middle
    let bits := Nat.log2 n / k + 1
    let root := go (bits + 2) (2 ^ (bits - 1)) (2 ^ bits)
    if root ^ k = n then some root else none

/-- The same of a fraction in lowest terms. -/
def rootOfParts (k : Nat) (own : Nat × Nat) : Option (Nat × Nat) := do
  return (← rootExactly k own.1, ← rootExactly k own.2)

/-- A fraction in lowest terms. -/
def lowest (own : Nat × Nat) : Nat × Nat := let d := Nat.gcd own.1 own.2; (own.1 / max 1 d, own.2 / max 1 d)

/-- The root of a root, as often as a denominator of twos and fives says. -/
def rootFor : (fuel : Nat) → (denominator : Nat) → Nat × Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, denominator, own =>
    if denominator = 1 || own = (1, 1) then some own
    else if denominator % 2 = 0 then (rootOfParts 2 own).bind (rootFor fuel (denominator / 2))
    else if denominator % 5 = 0 then (rootOfParts 5 own).bind (rootFor fuel (denominator / 5))
    else (rootOfParts denominator own).bind (rootFor fuel 1)

/-- x ^ (± a/b) for x above zero and not 1, and a/b above zero. -/
def raised (isNegative : Bool) (x : Nat × Nat) (isBelow : Bool) (y : Nat × Nat) : Answer :=
  let (x, y) := (lowest x, lowest y)
  let digits := (if at_.format.base = 2 then 1 else 4) * at_.format.precision
  let bits := Nat.log2 x.1 + Nat.log2 x.2
  -- How great the logarithm of the result is.
  let exponent := size y + Nat.log2 ((Interval.log 80 x.1 x.2).size) - 80
  let simple := x.1 = 1 || x.2 = 1 || bits < 64
  let exact? : Option (Nat × Nat) :=
    if 20 ≤ exponent || (y.1 * (bits + 1) > 64 * digits && !(simple && exponent < 15)) then none
    else (rootFor 4000 y.2 x).map fun root => (root.1 ^ y.1, root.2 ^ y.1)
  match exact? with
  | some (a, b) => if isBelow then ratio at_ isNegative b a else ratio at_ isNegative a b
  | none =>
    -- Whether the result is less than 1.
    let isLess := (x.1 < x.2) != isBelow
    if 24 ≤ exponent then real at_ fun _ => negative isNegative (far isLess)
    else if exponent < -(digits + 8 : Int) then near at_ ((one at_).withSign isNegative) isLess
    else
      real at_ fun n => negative isNegative <| .exp n fun w =>
        let more := (max 0 (size y)).toNat + 8
        let own := ((Interval.log (w + more) x.1 x.2).times y.1).over y.2 |>.lower more
        if isBelow then own.neg else own

/-- Whether a finite number is whole, and whether it is odd. -/
def parity (own : Nat × Nat) : Bool × Bool := (own.1 % own.2 = 0, own.1 % own.2 = 0 && own.1 / own.2 % 2 = 1)

/-- C23 F.10.5.5, 7.12.8.5p2/1 to 7.12.8.5p2/4, 7.12.8.5p3, F.10.5.5p1/1 to F.10.5.5p1/19 -/
def pow (x y : Number) : Answer :=
  let (a, b) := (parts at_ x, parts at_ y)
  if !x.isNan && x.isFinite && !x.isNegative && a.1 = a.2 && !y.isSignaling then exactly (one at_)
  else if y.isZero && !x.isSignaling then exactly (one at_)
  else
    match x, y with
    | .nan .., _ | _, .nan .. => ofNan at_ [x, y]
    | .finite s c _, .infinity s' =>
      if c = 0 then exactly (if s' then .infinity false else .zero at_.format)
      else if a.1 = a.2 then exactly (one at_)
      else
        let _ := s
        exactly (if (a.1 < a.2) = s' then .infinity false else .zero at_.format)
    | .infinity s, .infinity s' => let _ := s; exactly (if s' then .zero at_.format else .infinity false)
    | .infinity s, .finite s' _ _ =>
      let isNegative := s && (parity b).2
      exactly (if s' then .zero at_.format isNegative else .infinity isNegative)
    | .finite s c _, .finite s' _ _ =>
      let (isWhole, isOdd) := parity b
      if c = 0 then (if s' then poleError (s && isOdd) else exactly (.zero at_.format (s && isOdd)))
      else if s && !isWhole then domainError at_
      else if a.1 = a.2 then whole at_ (if isOdd then -1 else 1)
      else raised at_ (s && isOdd) a s' b

/-- C23 F.10.5.6, 7.12.8.6p2/1 to 7.12.8.6p2/3, 7.12.8.6p3, F.10.5.6p1/1 to F.10.5.6p1/6 -/
def pown (x : Number) (n : Int) : Answer :=
  if n = 0 && !x.isSignaling then exactly (one at_)
  else
    let isOdd := n % 2 ≠ 0
    match x with
    | .nan .. => ofNan at_ [x]
    | .infinity s => exactly (if n < 0 then .zero at_.format (s && isOdd) else .infinity (s && isOdd))
    | .finite s c _ =>
      let a := parts at_ x
      if c = 0 then (if n < 0 then poleError (s && isOdd) else exactly (.zero at_.format (s && isOdd)))
      else if a.1 = a.2 then whole at_ (if s && isOdd then -1 else 1)
      else raised at_ (s && isOdd) a (n < 0) (n.natAbs, 1)

/-- C23 F.10.5.7, 7.12.8.7p1/10, 7.12.8.7p2/1 to 7.12.8.7p2/5, 7.12.8.7p3, F.10.5.7p1/1 to F.10.5.7p1/9: as e to the power y·ln x. -/
def powr (x y : Number) : Answer :=
  let a := parts at_ x
  match x, y with
  | .nan .., _ | _, .nan .. => ofNan at_ [x, y]
  | .finite s c _, .infinity s' =>
    if s && c ≠ 0 then domainError at_
    else if c = 0 then exactly (if s' then .infinity false else .zero at_.format)
    else if a.1 = a.2 then domainError at_
    else exactly (if (a.1 < a.2) = s' then .infinity false else .zero at_.format)
  | .infinity s, .infinity s' => if s then domainError at_ else exactly (if s' then .zero at_.format else .infinity false)
  | .infinity s, .finite s' c' _ => if s || c' = 0 then domainError at_ else exactly (if s' then .zero at_.format else .infinity false)
  | .finite s c _, .finite s' c' _ =>
    if s && c ≠ 0 then domainError at_
    else if c = 0 then (if c' = 0 then domainError at_ else if s' then poleError false else exactly (.zero at_.format))
    else if c' = 0 || a.1 = a.2 then exactly (one at_)
    else raised at_ false a s' (parts at_ y)

/-- C23 F.10.5.2, 7.12.8.2p2/1 to 7.12.8.2p2/3, 7.12.8.2p3, F.10.5.2p1/1 to F.10.5.2p1/6: (1 + x) to the power n. -/
def compoundn (x : Number) (n : Int) : Answer :=
  match x with
  | .nan _ isSignaling _ => if n = 0 && !isSignaling then exactly (one at_) else ofNan at_ [x]
  | .infinity s => if s then domainError at_ else if n = 0 then exactly (one at_) else exactly (if n < 0 then .zero at_.format else .infinity false)
  | .finite s c _ =>
    let own := parts at_ x
    if s && own.2 < own.1 then domainError at_
    else if n = 0 || c = 0 then exactly (one at_)
    else if s && own.1 = own.2 then (if n < 0 then poleError false else exactly (.zero at_.format))
    else raised at_ false (if s then own.2 - own.1 else own.2 + own.1, own.2) (n < 0) (n.natAbs, 1)

/-- C23 F.10.5.8, 7.12.8.8p2/1 to 7.12.8.8p2/3, 7.12.8.8p3, F.10.5.8p1/1 to F.10.5.8p1/12 -/
def rootn (x : Number) (n : Int) : Answer :=
  let isOdd := n % 2 ≠ 0
  if n = 0 then (if x.isNan then ⟨(ofNan at_ [x]).value, { invalid := true }, .domain⟩ else domainError at_)
  else
    match x with
    | .nan .. => ofNan at_ [x]
    | .infinity s => if s && !isOdd then domainError at_ else exactly (if n < 0 then .zero at_.format s else .infinity s)
    | .finite s c _ =>
      let a := parts at_ x
      if c = 0 then (if n < 0 then poleError (s && isOdd) else exactly (.zero at_.format (s && isOdd)))
      else if s && !isOdd then domainError at_
      else if a.1 = a.2 then whole at_ (if s then -1 else 1)
      else raised at_ s a (n < 0) (1, n.natAbs)

/-- C23 F.10.5.1, 7.12.8.1p2, 7.12.8.1p3, F.10.5.1p1/1, F.10.5.1p1/2 -/
def cbrt (x : Number) : Answer :=
  match x with
  | .infinity _ => exactly x
  | _ => rootn at_ x 3

/-- The square root of a fraction, with all digits that rounding needs. -/
def squareRootOf (own : Nat × Nat) : Answer :=
  let base := at_.format.base
  -- So many pairs of digits that the root has more than the precision.
  let length : Int := (digits base own.1 : Int) - digits base own.2
  let pairs : Int := at_.format.precision + 3 - length / 2
  let (a, b) := if 0 ≤ pairs then (own.1 * base ^ (2 * pairs.toNat), own.2) else (own.1, own.2 * base ^ (2 * (-pairs).toNat))
  let root := rootOf (a / b)
  rounded (round at_.format at_.mode 0 ⟨false, root, -pairs, root * root * b ≠ a⟩)

/-- C23 F.10.5.9, 7.12.8.9p2/1 to 7.12.8.9p2/3, 7.12.8.9p3, F.10.5.9p1/1 to F.10.5.9p1/3 -/
def rsqrt (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity s => if s then domainError at_ else exactly (.zero at_.format)
  | .finite s c _ =>
    if c = 0 then poleError s
    else if s then domainError at_
    else let own := parts at_ x; squareRootOf at_ (own.2, own.1)

/-- C23 F.10.5.4, 7.12.8.4p2/1, 7.12.8.4p2/2, 7.12.8.4p3, F.10.5.4p1/1 to F.10.5.4p1/4 -/
def hypot (x y : Number) : Answer :=
  if (x.isInfinite || y.isInfinite) && !x.isSignaling && !y.isSignaling then exactly (.infinity false)
  else
    match x, y with
    | .finite _ c _, .finite _ c' _ =>
      let (a, b) := (parts at_ x, parts at_ y)
      if c = 0 then rounded (round at_.format at_.mode 0 (match y with | .finite _ c q => ⟨false, c, q, false⟩ | _ => ⟨false, 0, 0, false⟩))
      else if c' = 0 then rounded (round at_.format at_.mode 0 (match x with | .finite _ c q => ⟨false, c, q, false⟩ | _ => ⟨false, 0, 0, false⟩))
      else
        let digits : Int := (if at_.format.base = 2 then 1 else 4) * at_.format.precision + 8
        if size b + digits < size a then near at_ (x.withSign false) false
        else if size a + digits < size b then near at_ (y.withSign false) false
        else squareRootOf at_ (a.1 * a.1 * (b.2 * b.2) + b.1 * b.1 * (a.2 * a.2), a.2 * a.2 * (b.2 * b.2))
    | _, _ => ofNan at_ [x, y]

/-! ## The error function -/

/-- 2/√π · e^(−x²) · Σ 2ᵏ x^(2k+1)/(1·3·…·(2k+1)) for 0 < x < 4. -/
def erfSeries (n : Nat) (own : Nat × Nat) : Interval :=
  let w := n + 40
  let x := Interval.ofRatio w own.1 own.2
  let square := (x.mul w x).times 2
  let rec go : Nat → Nat → Interval → Interval → Interval
    | 0, _, _, sum => sum
    | fuel + 1, k, term, sum =>
      let term := (term.mul w square).over (2 * k + 1)
      let sum := sum + term
      -- From there on each term is less than half of the one before.
      if term.size ≤ 2 && 64 ≤ k then sum.widen 4 else go fuel (k + 1) term sum
  let sum := go (2 * w + 200) 1 x x
  let front := fixed w (powerOf .e true (own.1 * own.1, own.2 * own.2) w)
  (((sum.mul w front).times 2).div w ((Interval.pi w).sqrt w)).lower 40

/-- e^(−x²)/√π times a continued fraction, which two ends hold between them, for x from 3 on. -/
def erfcFraction (n : Nat) (own : Nat × Nat) : Bounds :=
  let w := n + 20
  let x := Interval.ofRatio w own.1 own.2
  let least := own.1 / own.2
  let count := w * w / (8 * least * least) + 16
  let evaluate (count : Nat) : Interval :=
    (List.range count).foldl (fun (t : Interval) (i : Nat) => x + ((Interval.ofInt w ((count - i : Nat) : Int)).over 2).div w t) x
  let (a, b) := (evaluate count, evaluate (count + 1))
  let t : Interval := ⟨min a.lo b.lo, max a.hi b.hi⟩
  let front := powerOf .e true (own.1 * own.1, own.2 * own.2) w
  quotient w front (.of w (t.mul w ((Interval.pi w).sqrt w)))

/-- Whether the difference to the end is less than any format can tell. -/
def isFar (own : Nat × Nat) : Bool := (4 * at_.format.precision + 16) * own.2 * own.2 < own.1 * own.1

/-- C23 F.10.6.1, 7.12.9.1p2/1, 7.12.9.1p2/2, 7.12.9.1p3/1, 7.12.9.1p3/2, F.10.6.1p1/1, F.10.6.1p1/2 -/
def erf (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity s => whole at_ (if s then -1 else 1)
  | .finite s c _ =>
    let own := parts at_ x
    if c = 0 then exactly (.zero at_.format s)
    else if isTiny at_ own then tiny at_ x fun n => (Interval.ofInt n 2).div n ((Interval.pi n).sqrt n)
    else if isFar at_ own then near at_ ((one at_).withSign s) true
    else if own.1 < 3 * own.2 then real at_ fun n => negative s (.of n (erfSeries n own))
    else real at_ fun n => negative s (.of n (Interval.ofInt n 1 - fixed n (erfcFraction n own)))

/-- C23 F.10.6.2, 7.12.9.2p2/1, 7.12.9.2p2/2, 7.12.9.2p3/1 to 7.12.9.2p3/3, F.10.6.2p1/1, F.10.6.2p1/2 -/
def erfc (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity s => if s then whole at_ 2 else exactly (.zero at_.format)
  | .finite s c _ =>
    let own := parts at_ x
    if c = 0 then exactly (one at_)
    else if isTiny at_ own then near at_ (one at_) (!s)
    else if s && isFar at_ own then near at_ ((whole at_ 2).value) true
    else if own.1 < 3 * own.2 then real at_ fun n => .of n (let e := erfSeries n own; if s then Interval.ofInt n 1 + e else Interval.ofInt n 1 - e)
    else if s then real at_ fun n => .of n (Interval.ofInt n 2 - fixed n (erfcFraction n own))
    else if 16 ≤ size own then real at_ fun _ => far true
    else real at_ fun n => erfcFraction n own

/-! ## The gamma function -/

/-- The first tangent numbers: 1, 2, 16, 272, … -/
def tangentNumbers (count : Nat) : Array Nat :=
  let start := (List.range count).foldl (fun (all : Array Nat) k => all.push (if k = 0 then 1 else k * all.getD (k - 1) 0)) #[]
  (List.range count).foldl (fun all k =>
    if k = 0 then all
    else (List.range (count - k)).foldl (fun (all : Array Nat) i =>
      let j := k + i
      all.setIfInBounds j ((j - k) * all.getD (j - 1) 0 + (j - k + 2) * all.getD j 0)) all) start

/-- ln Γ(z) by Stirling's series, for a z that is great enough for so many digits: what is left out is less than the next term. -/
def stirling (n : Nat) (z : Nat × Nat) : Interval :=
  let w := n + 16
  let log := Interval.log w z.1 z.2
  let own := Interval.ofRatio w z.1 z.2
  let half := (Interval.ofInt w 1).over 2
  let front := (own - half).mul w log - own + (Interval.logOf w ((Interval.pi w).times 2)).over 2
  let count := n / 5 + 4
  let numbers := tangentNumbers count
  let rec go : Nat → Nat → Nat × Nat → Interval → Interval
    | 0, _, _, sum => sum
    | fuel + 1, k, (a, b), sum =>
      -- B₂ₖ = ± 2k·Tₖ/(4ᵏ(4ᵏ − 1)), divided by 2k(2k − 1)·z^(2k−1), which a/b is without the rest. The numbers grow much faster than the powers, so that these have to be exact.
      let term := Interval.ofRatio w ((numbers.getD (k - 1) 0 : Nat) * a : Nat) ((2 * k - 1) * (4 ^ k * (4 ^ k - 1)) * b)
      let isLast := term.size ≤ 2 || fuel = 0
      if isLast then sum.widen (term.size + 2)
      else go fuel (k + 1) (a * (z.2 * z.2), b * (z.1 * z.1)) (if k % 2 = 1 then sum + term else sum - term)
  (front + go count 1 (z.2, z.1) ⟨0, 0⟩).lower 16

/-- How many steps an argument goes up so that Stirling's series is good, and the product of what one has to divide by. -/
def steps (n : Nat) (x : Nat × Nat) : Nat := n / 4 + 8 - min (n / 4 + 8) (x.1 / x.2)

/-- Γ(x) for x above zero. -/
def gammaOf (n : Nat) (x : Nat × Nat) : Bounds :=
  let w := n + 16
  let count := steps w x
  let product := (List.range count).foldl (fun p i => p * (x.1 + i * x.2)) 1
  let top := Bounds.exp w fun w => stirling w (x.1 + count * x.2, x.2)
  times w top (ofParts w (x.2 ^ count, product))

/-- ln Γ(x) for x above zero. -/
def logGammaOf (n : Nat) (x : Nat × Nat) : Interval :=
  let count := steps n x
  let product := (List.range count).foldl (fun p i => p * (x.1 + i * x.2)) 1
  let top := stirling n (x.1 + count * x.2, x.2)
  if count = 0 then top else top - .log n product (x.2 ^ count)

/-- C23 F.10.6.4, 7.12.9.4p2/1, 7.12.9.4p2/2, 7.12.9.4p3, F.10.6.4p1/1 to F.10.6.4p1/4 -/
def tgamma (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity s => if s then domainError at_ else exactly x
  | .finite s c _ =>
    let own := parts at_ x
    if c = 0 then poleError s
    else if !s then
      if 16 ≤ size own then real at_ fun _ => far false
      else if own.1 % own.2 = 0 && own.1 / own.2 < 2000 then
        whole at_ ((List.range (own.1 / own.2)).foldl (fun p i => p * max 1 i) 1 : Nat)
      else real at_ fun n => gammaOf n own
    else if own.1 % own.2 = 0 then domainError at_
    else
      -- π/(sin(πx)·Γ(1 − x)), whose sign is the one of the sine.
      let isNegative := own.1 / own.2 % 2 = 0
      if 16 ≤ size own then real at_ fun _ => negative isNegative (far true)
      else
        real at_ fun n =>
          let w := 2 * n
          let sine := (Interval.sinCosPi w own.1 own.2).1
          let sine := if sine.hi ≤ 0 then sine.neg else sine
          -- A tiny argument has a tiny sine: then it is π times that.
          let sine : Bounds := if isTiny at_ own then times w (ofParts w own) (.of w ((Interval.pi w).widen (2 ^ (w - min w (2 * at_.format.precision + 4))))) else .of w sine
          negative isNegative (quotient w (.of w (.pi w)) (times w sine (gammaOf w (own.2 + own.1, own.2))))

/-- C23 F.10.6.3, 7.12.9.3p2/1, 7.12.9.3p2/2, 7.12.9.3p3, F.10.6.3p1/1 to F.10.6.3p1/5 -/
def lgamma (x : Number) : Answer :=
  match x with
  | .nan .. => ofNan at_ [x]
  | .infinity _ => exactly (.infinity false)
  | .finite s c _ =>
    let own := parts at_ x
    if c = 0 then poleError false
    else if !s then
      if own.1 = own.2 || own.1 = 2 * own.2 then exactly (.zero at_.format) else real at_ fun n => .of n (logGammaOf n own)
    else if own.1 % own.2 = 0 then poleError false
    else if isTiny at_ own then real at_ fun n => .of n (-.log n own.1 own.2 + ⟨-(2 ^ (n - min n (at_.format.precision + 6)) : Int), 2 ^ (n - min n (at_.format.precision + 6))⟩)
    else
      real at_ fun n =>
        let w := n + 8
        let sine := (Interval.sinCosPi w own.1 own.2).1
        let sine := if sine.hi ≤ 0 then sine.neg else sine
        let sine : Interval := ⟨max 1 sine.lo, max 1 sine.hi⟩
        .of n ((Interval.logOf w (.pi w) - Interval.logOf w sine - logGammaOf w (own.2 + own.1, own.2)).lower 8)

end Elementary

end IsoC.Floating
