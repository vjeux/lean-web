import IsoC.Floating.Elementary
import IsoC.Headers.Generic
import IsoC.Library.Numbers
import IsoC.Library.Utilities

/-!
# <math.h> and <fenv.h>

C23 7.12 and 7.6, with what Annex F asks of both. Each family of functions has one definition for every floating type, by its format; what a wrong argument does to `errno` and to the exceptions is said in one place (C23 7.12.2).
-/

namespace IsoC.Library.Math

open Floating (Number Format Direction Mode Exceptions Answer Trouble Elementary.Place)
open Floating

/-! ## Results -/

/-- The widths of `_FloatN`, and of `_DecimalN` beside the three of 7.12, for which there are functions here: a profile has some of these types (C23 H.2.2p4/3, H.2.2p5/2). -/
def binaryWidths : List Nat := [16, 32, 64, 128, 256]
def decimalWidths : List Nat := [96, 160, 192, 256]

/-- The suffixes of the functions, and the type of each (C23 7.12.1p11, H.11.3p1). -/
def suffixes : List (String × FloatingType) :=
  let all : List FloatingType := [.double, .float, .longDouble, .decimal32, .decimal64, .decimal128] ++ binaryWidths.map .interchange ++ [.extended 32, .extended 64, .extended 128] ++ decimalWidths.map .decimalInterchange
    ++ [.decimalExtended 64, .decimalExtended 128]
  all.map fun type => (Headers.suffixOf type, type)

def placeOf (type : FloatingType) : Lib Elementary.Place := do
  return ⟨(← profile).format type, ← modeFor type.isDecimal⟩

/-- The same decimal number with a quantum exponent that is as near as possible to the preferred one, where it is exact (C23 5.3.5.3.4p9/5, 5.3.5.3.4p10). -/
def withQuantum (format : Format) (wanted : Int) (answer : Answer) : Answer :=
  match answer.value with
  | .finite s c q =>
    if format.base ≠ 10 || answer.flags.inexact then answer
    else let (c, q) := preferred format wanted c q; { answer with value := .finite s c q }
  | _ => answer

/-- What a function returns, and what it says about errors (C23 7.12.2). How near a result is to the exact one is up to the implementation (C23 5.3.5.3.3p20): so many units more or less. Whether a function raises “inexact” nobody knows (C23 F.10.1p10),
which matters only where a program may look at it. -/
def given (type : FloatingType) (answer : Answer) (isExact : Bool := false) : Lib Number := do
  let profile ← profile
  let library := profile.library
  let flags := answer.flags
  if library.mathSetsErrno then
    match answer.trouble with
    | .domain => fail "EDOM"
    | .pole => fail "ERANGE"
    | .none => if flags.overflow || flags.underflow then fail "ERANGE"
  let isOpen := !isExact && flags.inexact && !flags.overflow && !flags.underflow && (← read).pragmas.accesses
  let isQuiet ← if isOpen then ask "F.10.1" 10 2 else pure 0
  if library.mathRaises then raise { flags with inexact := flags.inexact && isQuiet = 0 }
  if isExact || !flags.inexact || library.accuracy = 0 then return answer.value
  let format := profile.format type
  let distance ← ask "5.3.5.3.3" 20 (2 * library.accuracy + 1)
  return (List.range ((distance + 1) / 2)).foldl (fun x _ => if distance % 2 = 1 then nextUp format x else nextDown format x) answer.value

/-- A result of an operation of ISO/IEC 60559 (C23 F.3): one that is invalid is a domain error, and one that divides by zero a pole error. -/
def operation (type : FloatingType) (own : Number × Exceptions) : Lib Number := do
  given type ⟨own.1, own.2, if own.2.invalid then .domain else if own.2.divideByZero then .pole else .none⟩ true

/-- The quantum exponent of an argument. -/
def quantumOf : Number → Int
  | .finite _ _ q => q
  | _ => 0

/-- An object that a function gives a number to. -/
def storeNumber (pointer : Pointer) (type : FloatingType) (x : Number) : Lib Unit := store pointer (.floating type) (.floating x)

/-- An object gets a value that nobody knows. -/
def storeUnknown (pointer : Pointer) (type : Ty) : Lib Unit := do writeArray pointer (List.replicate ((← types).size type) .indeterminate)

/-! ## Functions of one or two real numbers -/

abbrev Unary := Elementary.Place → Number → Answer
abbrev Binary := Elementary.Place → Number → Number → Answer

/-- The functions of C23 7.12.5 to 7.12.9 with one argument, with the preferred quantum exponent of each. -/
def unaries : List (String × Unary × (Int → Int)) :=
  let plain (_ : Int) : Int := 0
  [("acos", (Elementary.acos · false), plain), ("asin", (Elementary.asin · false), plain), ("atan", (Elementary.atan · false), plain), ("cos", Elementary.cos, plain), ("sin", Elementary.sin, plain), ("tan", Elementary.tan, plain),
    ("acospi", (Elementary.acos · true), plain), ("asinpi", (Elementary.asin · true), plain), ("atanpi", (Elementary.atan · true), plain), ("cospi", Elementary.cospi, plain), ("sinpi", Elementary.sinpi, plain),
    ("tanpi", Elementary.tanpi, plain), ("acosh", Elementary.acosh, plain), ("asinh", Elementary.asinh, plain), ("atanh", Elementary.atanh, plain), ("cosh", Elementary.cosh, plain), ("sinh", Elementary.sinh, plain),
    ("tanh", Elementary.tanh, plain), ("exp", (Elementary.exp · .e false), plain), ("exp10", (Elementary.exp · .ten false), plain), ("exp10m1", (Elementary.exp · .ten true), plain), ("exp2", (Elementary.exp · .two false), plain),
    ("exp2m1", (Elementary.exp · .two true), plain), ("expm1", (Elementary.exp · .e true), plain), ("log", (Elementary.log · .e), plain), ("log10", (Elementary.log · .ten), plain), ("log10p1", (Elementary.logp1 · .ten), plain),
    ("log1p", (Elementary.logp1 · .e), plain), ("logp1", (Elementary.logp1 · .e), plain), ("log2", (Elementary.log · .two), plain), ("log2p1", (Elementary.logp1 · .two), plain), ("cbrt", Elementary.cbrt, (·.fdiv 3)),
    ("rsqrt", Elementary.rsqrt, fun q => -(q.fdiv 2)), ("erf", Elementary.erf, plain), ("erfc", Elementary.erfc, plain), ("lgamma", Elementary.lgamma, plain), ("tgamma", Elementary.tgamma, plain)]

/-- y times a quantum exponent, rounded down. -/
def scaled (place : Elementary.Place) (y : Number) (q : Int) : Int :=
  let (a, b) := Elementary.parts place y
  ((if y.isNegative then -(a : Int) else a) * q).fdiv b

/-- Those with two. -/
def binaries : List (String × Binary × (Elementary.Place → Number → Number → Int)) :=
  [("atan2", (Elementary.atan2 · false), fun _ _ _ => 0), ("atan2pi", (Elementary.atan2 · true), fun _ _ _ => 0), ("hypot", Elementary.hypot, fun _ x y => min (quantumOf x) (quantumOf y)),
    ("pow", Elementary.pow, fun place x y => scaled place y (quantumOf x)), ("powr", Elementary.powr, fun place x y => scaled place y (quantumOf x))]

/-- Those with a whole number: C23 7.12.8.2, 7.12.8.6 and 7.12.8.8. -/
def integerPowers : List (String × (Elementary.Place → Number → Int → Answer) × (Int → Int → Int)) :=
  [("compoundn", Elementary.compoundn, fun q n => n * min 0 q), ("pown", Elementary.pown, fun q n => n * q), ("rootn", Elementary.rootn, fun q n => q.fdiv n)]

def unary (f : Unary) (wanted : Int → Int) (type : FloatingType) (x : Number) : Lib Number := do
  let place ← placeOf type
  given type (withQuantum place.format (wanted (quantumOf x)) (f place x))

def binary (f : Binary) (wanted : Elementary.Place → Number → Number → Int) (type : FloatingType) (x y : Number) : Lib Number := do
  let place ← placeOf type
  given type (withQuantum place.format (wanted place x y) (f place x y))

def integerPower (f : Elementary.Place → Number → Int → Answer) (wanted : Int → Int → Int) (type : FloatingType) (x : Number) (n : Int) : Lib Number := do
  let place ← placeOf type
  given type (withQuantum place.format (wanted (quantumOf x) n) (f place x n))

/-! ## Parts of a number -/

/-- The exponent that a finite number has when its first digit stands in front of the point (C23 7.12.7.17p2). -/
def exponentOf (format : Format) (c : Nat) (q : Int) : Int := q + digits format.base c - 1

/-- C23 7.12.7.7, F.10.4.7 -/
def frexp (type : FloatingType) (value : Number) (p : Pointer) : Lib Number := do
  let format := (← profile).format type
  match value with
  | .finite s c q =>
    if c = 0 then store p .int (.integer 0); return value
    let length := digits format.base c
    store p .int (.integer (q + length))
    return (round format {} (-length) ⟨s, c, -length, false⟩).1
  | .infinity _ => storeUnknown p .int; return value
  | .nan .. =>
    storeUnknown p .int
    operation type (propagate (← modeFor type.isDecimal) [value])

/-- C23 7.12.7.8 and 7.12.7.10, F.10.4.8 -/
def ilogb (result : IntegerType) (type : FloatingType) (x : Number) : Lib Int := do
  let profile ← profile
  let (least, greatest) := (profile.integers.least result, profile.integers.greatestOf result)
  let wrong (n : Int) : Lib Int := do
    fail "EDOM"
    raise { invalid := true }
    return n
  match x with
  | .finite _ c q => if c = 0 then wrong least else return exponentOf (profile.format type) c q
  | .infinity _ => wrong greatest
  | .nan .. => wrong least

/-- C23 7.12.7.17, F.10.4.17 -/
def logb (type : FloatingType) (x : Number) : Lib Number := do
  let place ← placeOf type
  match x with
  | .finite _ c q => given type (if c = 0 then Elementary.poleError true else Elementary.whole place (exponentOf place.format c q)) true
  | .infinity _ => return .infinity false
  | .nan .. => operation type (propagate place.mode [x])

/-- x times the base to a whole number (C23 7.12.7.9, 7.12.7.19, F.10.4.19). -/
def scalbn (type : FloatingType) (x : Number) (n : Int) : Lib Number := do
  let place ← placeOf type
  let format := place.format
  match x with
  | .finite s c q =>
    if c = 0 then return if format.base = 2 then x else .finite s 0 (max format.leastQuantum (min format.greatestQuantum (q + n)))
    -- One that is far below every number need not be written out.
    let lowest := format.leastQuantum - format.precision - 8
    if q + n < lowest - format.precision then operation type (round format place.mode lowest ⟨s, 1, lowest, true⟩)
    else operation type (round format place.mode (q + n) ⟨s, c, q + n, false⟩)
  | .infinity _ => return x
  | .nan .. => operation type (propagate place.mode [x])

/-- C23 7.12.7.18, F.10.4.18 -/
def modf (type : FloatingType) (x : Number) (iptr : Pointer) : Lib Number := do
  let place ← placeOf type
  let format := place.format
  match x with
  | .finite s c q =>
    if 0 ≤ q then
      storeNumber iptr type x
      return .finite s 0 (if format.base = 2 then format.leastQuantum else q)
    let unit := format.base ^ (-q).toNat
    let (whole, rest) := (c / unit, c % unit)
    storeNumber iptr type (round format {} 0 ⟨s, whole, 0, false⟩).1
    return (round format {} q ⟨s, rest, q, false⟩).1
  | .infinity s => storeNumber iptr type x; return .zero format s
  | .nan .. =>
    let (own, flags) := propagate place.mode [x]
    storeNumber iptr type own
    operation type (own, flags)

/-- C23 7.12.8.3: also of a NaN that signals nothing but the sign changes (C23 F.10.5.3p2). -/
def fabs (_type : FloatingType) (x : Number) : Lib Number := return x.withSign false

/-- C23 7.12.12.1, F.10.9.1 -/
def copysign (_type : FloatingType) (x y : Number) : Lib Number := return x.withSign y.isNegative

/-- C23 7.12.8.10 -/
def sqrt (type : FloatingType) (x : Number) : Lib Number := do
  let place ← placeOf type
  operation type (squareRoot place.format place.mode x)

/-! ## Whole numbers near one -/

/-- C23 7.12.10.1 to 7.12.10.4, 7.12.10.6, 7.12.10.8 and 7.12.10.9: only `rint` says that something was lost (C23 F.10.7.4p1). -/
def integral (direction : Option Direction) (isLoud : Bool) (type : FloatingType) (x : Number) : Lib Number := do
  let place ← placeOf type
  let (own, isInexact, flags) := toIntegral place.format place.mode (direction.getD place.mode.direction) x
  let own := (withQuantum place.format (max (quantumOf x) 0) ⟨own, {}, .none⟩).value
  operation type (own, { flags with inexact := isLoud && isInexact })

/-- C23 7.12.10.5 and 7.12.10.7. Outside of the range nobody knows the result (C23 F.10.7.5p1/3). -/
def toWhole (direction : Option Direction) (isLoud : Bool) (result : IntegerType) (clause : String) (type : FloatingType) (x : Number) : Lib Int := do
  let profile ← profile
  let integers := profile.integers
  let wrong : Lib Int := do
    fail "EDOM"
    raise { invalid := true }
    return integers.least result + (← ask clause 2 (2 ^ integers.width result))
  match x with
  | .finite s c q =>
    let limit := 2 * integers.width result + 8
    if (limit : Int) < q then return ← wrong
    let (n, isInexact) := toInteger (profile.format type).base (direction.getD (← directionFor type.isDecimal)) s c q
    if !integers.represents result n then return ← wrong
    if isLoud && isInexact then raise { inexact := true }
    return n
  | _ => wrong

/-- C23 7.12.10.10 and 7.12.10.11, F.10.7.10 and F.10.7.11 -/
def fromfp (isSigned isLoud : Bool) (type : FloatingType) (x : Number) (rnd : Int) (width : Nat) : Lib Number := do
  let place ← placeOf type
  let clause := if isLoud then "7.12.10.11" else "7.12.10.10"
  let directions := [Direction.upward, .downward, .towardZero, .toNearestFromZero, .toNearest]
  -- C23 7.12.10.10p2/6
  let number ← if 0 ≤ rnd && rnd < 5 then pure rnd.toNat else ask clause 2 5
  let wrong : Lib Number := do given type (Elementary.domainError place)
  match x with
  | .finite s c q =>
    if width = 0 || (width : Int) + 8 < q then return ← wrong
    let (n, isInexact) := toInteger place.format.base (directions.getD number .toNearest) s c q
    let (least, greatest) : Int × Int := if isSigned then (-(2 ^ (width - 1)), 2 ^ (width - 1) - 1) else (0, 2 ^ width - 1)
    if n < least || greatest < n then return ← wrong
    let (own, _) := round place.format place.mode 0 ⟨s, n.natAbs, 0, false⟩
    operation type (own, { inexact := isLoud && isInexact })
  | _ => wrong

/-! ## Remainders -/

/-- C23 7.12.11.1 and 7.12.11.2, F.10.8.1 and F.10.8.2 -/
def remainderOf (isNearest : Bool) (type : FloatingType) (x y : Number) : Lib Number := do
  let place ← placeOf type
  let (own, _, flags) := Floating.remainder place.format place.mode isNearest x y
  operation type (own, flags)

/-- C23 7.12.11.3: of the quotient the last three bits are stored (C23 F.10.8.3). -/
def remquo (type : FloatingType) (x y : Number) (quo : Pointer) : Lib Number := do
  let place ← placeOf type
  let (own, n, flags) := Floating.remainder place.format place.mode true x y
  if own.isNan then storeUnknown quo .int
  else store quo .int (.integer (if n < 0 then -(n.natAbs % 8 : Nat) else (n.natAbs % 8 : Nat)))
  operation type (own, flags)

/-! ## Next to a number -/

/-- C23 7.12.12.3 and 7.12.12.4, F.10.9.3. The second argument can have a wider type. -/
def nextafter (type other : FloatingType) (x y : Number) : Lib Number := do
  let place ← placeOf type
  let format := place.format
  match compareNumbers format.base x y with
  | none => operation type (propagate place.mode [x, y])
  | some .eq => return (convert ((← profile).format other) format place.mode y).1
  | some order =>
    let own := if order = .lt then nextUp format x else nextDown format x
    let isSmall := match own with
      | .finite _ c q => q = format.leastQuantum && c < format.base ^ (format.precision - 1)
      | _ => false
    given type ⟨own, { overflow := own.isInfinite, underflow := isSmall, inexact := own.isInfinite || isSmall }, .none⟩ true

/-- C23 7.12.12.5 and 7.12.12.6, F.10.9.5 and F.10.9.6 -/
def nextTo (isUp : Bool) (type : FloatingType) (x : Number) : Lib Number := do
  let format := (← profile).format type
  operation type (if isUp then nextUp format x else nextDown format x, { invalid := x.isSignaling })

/-- C23 7.12.12.2 -/
def nan (type : FloatingType) (tagp : Pointer) : Lib Number := do
  let tag := (← stringAt tagp).map (·.toNat)
  let isSequence := tag.all fun c => Locale.isAlnum c || c = 95
  return (numberOf ((← profile).format type) (← modeFor type.isDecimal) false (.nan (if isSequence then tag else []))).1

/-- C23 7.12.12.7, F.10.9.7 -/
def canonicalize (type : FloatingType) (cx x : Pointer) : Lib Int := do
  let .floating own ← load x (.floating type) | unsupported "7.12.12.7" 2
  if own.isSignaling then raise { invalid := true }
  storeNumber cx type own.quiet
  return 0

/-! ## Greater and less -/

/-- C23 7.12.13.1 -/
def fdim (type : FloatingType) (x y : Number) : Lib Number := do
  let place ← placeOf type
  match compareNumbers place.format.base x y with
  | none => operation type (propagate place.mode [x, y])
  | some .gt => operation type (subtract place.format place.mode x y)
  | some _ => return .zero place.format

/-- Which one is taken of two numbers: the greater or the less one, by their size without the sign first if that is asked for, and −0 is less than +0 (C23 7.12.13.4p2/2, 7.12.13.6p2). -/
def extreme (base : Nat) (isMaximum isBySize : Bool) (x y : Number) : Number :=
  let order (x y : Number) : Ordering := (compareNumbers base x y).getD .eq
  let first := if isBySize then order (x.withSign false) (y.withSign false) else .eq
  let order := if first ≠ .eq then first else
    match order x y with
    | .eq => if x.isNegative = y.isNegative then .gt else if x.isNegative then .lt else .gt
    | other => other
  if (order = .lt) = isMaximum then y else x

/-- C23 7.12.13.2 to 7.12.13.11, F.10.10.2 to F.10.10.5. `prefersNumber` where a NaN beside a number is as if it weren't there. -/
def extremeOf (isMaximum isBySize prefersNumber : Bool) (type : FloatingType) (x y : Number) : Lib Number := do
  let place ← placeOf type
  let flags : Exceptions := { invalid := x.isSignaling || y.isSignaling }
  let own :=
    if x.isNan || y.isNan then
      if prefersNumber && !(x.isNan && y.isNan) then (if x.isNan then y else x) else (propagate place.mode [x, y]).1
    else extreme place.format.base isMaximum isBySize x y
  -- A NaN that signals is no domain error here (C23 7.12.2p2/3).
  raise flags
  return own

/-! ## Operations with one rounding -/

/-- C23 7.12.14.1 and 7.12.15: the arguments have the type of their own, and the result is rounded once to that of the function. -/
def fma (type : FloatingType) (x y z : Number) : Lib Number := do
  let place ← placeOf type
  operation type (fusedMultiplyAdd place.format place.mode x y z)

def narrowed (own : Format → Mode → Number → Number → Number × Exceptions) (type : FloatingType) (x y : Number) : Lib Number := do
  let place ← placeOf type
  operation type (own place.format place.mode x y)

/-- The prefixes and suffixes of the functions that round to a narrower type (C23 7.12.15.1p1). -/
def narrowings : List (String × String × FloatingType) :=
  let further := suffixes.filter fun (_, type) => !type.isStandard
  [("f", "", .float), ("f", "l", .float), ("d", "l", .double)]
    -- C23 H.11.3p1/23. Those that no header declares do no harm.
    ++ further.flatMap fun (front, type) => (further.filter fun (_, other) => other ≠ type && other.isDecimal = type.isDecimal).map fun (behind, _) => (front, behind, type)

/-! ## Decimal numbers -/

/-- C23 7.12.16.1 -/
def quantize (type : FloatingType) (x y : Number) : Lib Number := do
  let place ← placeOf type
  let format := place.format
  match x, y with
  | .finite s c q, .finite _ _ q' =>
    let (n, isInexact) := roundTo 10 place.mode.direction ⟨s, c, q, false⟩ q'
    if 10 ^ format.precision ≤ n then given type (Elementary.domainError place)
    else operation type (.finite s n q', { inexact := isInexact })
  | .infinity _, .infinity _ => return x
  | .nan .., _ | _, .nan .. => operation type (propagate place.mode [x, y])
  | _, _ => given type (Elementary.domainError place)

/-- C23 7.12.16.2 -/
def samequantum (_type : FloatingType) (x y : Number) : Lib Int := do
  let isSame : Bool := match x, y with
    | .finite _ _ q, .finite _ _ q' => q == q'
    | .infinity _, .infinity _ | .nan .., .nan .. => true
    | _, _ => false
  if isSame then return 1 + (← ask "7.12.16.2" 3 (2 ^ 31 - 1)) else return 0

/-- C23 7.12.16.3 -/
def quantum (type : FloatingType) (x : Number) : Lib Number := do
  match x with
  | .finite _ _ q => return .finite false 1 q
  | .infinity _ => return .infinity false
  | .nan .. => operation type (propagate (← modeFor true) [x])

/-- C23 7.12.16.4 -/
def llquantexp (_type : FloatingType) (x : Number) : Lib Int := do
  match x with
  | .finite _ _ q => return q
  | _ =>
    fail "EDOM"
    raise { invalid := true }
    return (← profile).integers.least .longLong

/-! ## Which kind of number, and which order -/

/-- The kinds by the numbers of our header (C23 7.12.1p12). -/
def kindOf (format : Format) : Number → Int
  | .nan .. => 0
  | .infinity _ => 1
  | .finite _ c q => if c = 0 then 2 else if exponentOf format c q < format.least - 1 then 3 else 4

/-- Some number that isn't 0, where a property holds (C23 7.12.4). -/
def truth (clause : String) (holds : Bool) : Lib Int := do
  if holds then return 1 + (← ask clause 3 (2 ^ 31 - 1)) else return 0

/-- C23 7.12.4.3 to 7.12.4.11. None raises an exception, also not for a NaN that signals. -/
def tests : List (String × String × (Format → Number → Bool)) :=
  [("iscanonical", "7.12.4.3", fun _ _ => true), ("isfinite", "7.12.4.4", fun _ x => x.isFinite), ("isinf", "7.12.4.5", fun _ x => x.isInfinite), ("isnan", "7.12.4.6", fun _ x => x.isNan),
    ("isnormal", "7.12.4.7", fun format x => kindOf format x = 4), ("signbit", "7.12.4.8", fun _ x => x.isNegative), ("issignaling", "7.12.4.9", fun _ x => x.isSignaling),
    ("issubnormal", "7.12.4.10", fun format x => kindOf format x = 3), ("iszero", "7.12.4.11", fun _ x => x.isZero)]

/-- C23 7.12.18.2 to 7.12.18.7: a NaN that doesn't signal raises nothing. -/
def comparisons : List (String × (Option Ordering → Bool)) :=
  [("isgreater", (· = some .gt)), ("isgreaterequal", fun o => o = some .gt || o = some .eq), ("isless", (· = some .lt)), ("islessequal", fun o => o = some .lt || o = some .eq),
    ("islessgreater", fun o => o = some .lt || o = some .gt), ("isunordered", (· = none))]

def compared (holds : Option Ordering → Bool) (type : FloatingType) (x y : Number) : Lib Int := do
  if x.isSignaling || y.isSignaling then raise { invalid := true }
  return if holds (compareNumbers ((← profile).format type).base x y) then 1 else 0

/-- C23 7.12.18.8 -/
def iseqsig (type : FloatingType) (x y : Number) : Lib Int := do
  if x.isNan || y.isNan then
    fail "EDOM"
    raise { invalid := true }
  return if compareNumbers ((← profile).format type).base x y = some .eq then 1 else 0

/-- The order of ISO/IEC 60559 in which every number has its place (C23 F.10.13.2): a negative NaN, −∞, negative numbers, −0, +0, positive ones, +∞, and a positive NaN; of NaNs one that signals is nearer to the numbers, and then that with the lower payload.
Of two forms of one decimal number that with the lower exponent is nearer to zero. -/
def isInOrder (base : Nat) (x y : Number) : Bool :=
  if x.isNegative ≠ y.isNegative then x.isNegative
  else
    let isBelow (x y : Number) : Bool :=
      match x, y with
      | .nan _ a p, .nan _ b r => if a ≠ b then a else p ≤ r
      | .nan .., _ => false
      | _, .nan .. => true
      | _, _ =>
        match compareNumbers base (x.withSign false) (y.withSign false) with
        | some .lt => true
        | some .gt => false
        | _ => quantumOf x ≤ quantumOf y
    if x.isNegative then isBelow y x else isBelow x y

/-- C23 F.10.13.2 and F.10.13.3 -/
def totalorder (isBySize : Bool) (type : FloatingType) (x y : Pointer) : Lib Int := do
  let clause := if isBySize then "F.10.13.3" else "F.10.13.2"
  let .floating a ← load x (.floating type) | unsupported clause 2
  let .floating b ← load y (.floating type) | unsupported clause 2
  let (a, b) := if isBySize then (a.withSign false, b.withSign false) else (a, b)
  truth clause (isInOrder ((← profile).format type).base a b)

/-- C23 F.10.14.2 -/
def getpayload (type : FloatingType) (x : Pointer) : Lib Number := do
  let .floating own ← load x (.floating type) | unsupported "F.10.14.2" 2
  let place ← placeOf type
  return match own with
    | .nan _ _ payload => (Elementary.whole place payload).value
    | _ => (Elementary.whole place (-1)).value

/-- C23 F.10.14.3 and F.10.14.4. A payload has to fit beside the bit that tells the two kinds apart, and that of a NaN that signals isn't 0. -/
def setpayload (isSignaling : Bool) (type : FloatingType) (res : Pointer) (pl : Number) : Lib Int := do
  let format := (← profile).format type
  let limit := if format.base = 2 then 2 ^ (format.precision - 2) else 10 ^ (format.precision - 1)
  let payload? : Option Nat := match pl with
    | .finite s c q =>
      let (a, b) := fraction format.base c q
      if (s && c ≠ 0) || a % b ≠ 0 || limit ≤ a / b || (isSignaling && a = 0) then none else some (a / b)
    | _ => none
  match payload? with
  | some payload => storeNumber res type (.nan false isSignaling payload); return 0
  | none => storeNumber res type (.zero format); return 1

/-! ## <fenv.h> -/

/-- The exceptions by the bits of our header (C23 7.6.1p9). -/
def flagsOf (bits : Nat) : Exceptions := ⟨bits.testBit 0, bits.testBit 2, bits.testBit 3, bits.testBit 4, bits.testBit 5⟩
def bitsOf (flags : Exceptions) : Nat :=
  (if flags.invalid then 1 else 0) + (if flags.divideByZero then 4 else 0) + (if flags.overflow then 8 else 0) + (if flags.underflow then 16 else 0) + (if flags.inexact then 32 else 0)

/-- C23 7.6.5.1p1/3 -/
def exceptions (excepts : Int) : Lib Nat := do
  if excepts < 0 || Nat.land excepts.toNat 61 ≠ excepts.toNat then undefined "7.6.5.1" 1
  return excepts.toNat

/-- C23 7.6.2p2: whoever looks at the flags, or changes the modes, has to say so by the pragma. -/
def checkAccess : Lib Unit := do
  if !(← read).pragmas.accesses then undefined "7.6.2" 2

def modifyFlags (change : Nat → Nat) : Lib Unit :=
  onThread (Machine.modifyThread fun thread => { thread with environment := { thread.environment with flags := flagsOf (change (bitsOf thread.environment.flags)) } })

def currentFlags : Lib Nat := return bitsOf (← environment).flags

/-- C23 7.6.5.2 -/
def feclearexcept (excepts : Int) : Lib Int := do
  let own ← exceptions excepts
  modifyFlags fun bits => bits - Nat.land bits own
  return 0

/-- C23 7.6.5.3 -/
def fegetexceptflag (flagp : Pointer) (excepts : Int) : Lib Int := do
  let own ← exceptions excepts
  store flagp (.integer .unsignedShort) (.integer (Nat.land (← currentFlags) own))
  return 0

/-- C23 7.6.5.4 and 7.6.5.5 -/
def feraiseexcept (excepts : Int) : Lib Int := do
  let own ← exceptions excepts
  modifyFlags (Nat.lor · own)
  return 0

/-- C23 7.6.5.6 -/
def fesetexceptflag (flagp : Pointer) (excepts : Int) : Lib Int := do
  let own ← exceptions excepts
  let .integer stored ← load flagp (.integer .unsignedShort) | unsupported "7.6.5.6" 2
  modifyFlags fun bits => Nat.lor (bits - Nat.land bits own) (Nat.land stored.toNat own)
  return 0

/-- C23 7.6.5.7 -/
def fetestexceptflag (flagp : Pointer) (excepts : Int) : Lib Int := do
  let own ← exceptions excepts
  let .integer stored ← load flagp (.integer .unsignedShort) | unsupported "7.6.5.7" 2
  return Nat.land stored.toNat own

/-- C23 7.6.5.8 -/
def fetestexcept (excepts : Int) : Lib Int := do
  let own ← exceptions excepts
  checkAccess
  return Nat.land (← currentFlags) own

/-- The directions by the numbers of our header (C23 7.6.1p13, 7.6.1p14). -/
def directions : List (Int × Direction) := [(0, .toNearest), (1024, .downward), (2048, .upward), (3072, .towardZero)]
def decimalDirections : List (Int × Direction) := [(0, .toNearest), (1, .towardZero), (2, .upward), (3, .downward), (4, .toNearestFromZero)]

def numberIn (all : List (Int × Direction)) (direction : Direction) : Int := ((all.find? (·.2 = direction)).map (·.1)).getD (-1)

/-- C23 7.6.6.3 -/
def fegetround : Lib Int := return numberIn directions (← environment).rounding
/-- C23 7.6.6.4 -/
def fe_dec_getround : Lib Int := return numberIn decimalDirections (← environment).decimalRounding

/-- C23 7.6.6.6 and 7.6.6.7 -/
def setRound (isDecimal : Bool) (rnd : Int) : Lib Int := do
  match (if isDecimal then decimalDirections else directions).lookup rnd with
  | none => return 1
  | some direction =>
    if direction ≠ .toNearest then checkAccess
    onThread (Machine.modifyThread fun thread =>
      { thread with environment := if isDecimal then { thread.environment with decimalRounding := direction } else { thread.environment with rounding := direction } })
    return 0

/-- Whether a pointer is the one of `FE_DFL_ENV` and `FE_DFL_MODE` (C23 7.6.1p11, 7.6.1p17). -/
def isDefault (own : Pointer) : Bool := own.origin = .none && own.address = 2 ^ 64 - 1

/-- The modes in an object of ours, from a member on. -/
def loadModes (own : Pointer) (tag : String) : Lib (Direction × Direction) := do
  let .integer binary ← loadMember own tag "__iso_rounding" | unsupported "7.6.6.5" 2
  let .integer decimal ← loadMember own tag "__iso_decimal" | unsupported "7.6.6.5" 2
  let some binary := directions.lookup binary | undefined "7.6.6.5" 2
  let some decimal := decimalDirections.lookup decimal | undefined "7.6.6.5" 2
  return (binary, decimal)

def storeModes (own : Pointer) (tag : String) : Lib Unit := do
  let environment ← environment
  storeMember own tag "__iso_rounding" (.integer (numberIn directions environment.rounding))
  storeMember own tag "__iso_decimal" (.integer (numberIn decimalDirections environment.decimalRounding))

/-- C23 7.6.6.2 -/
def fegetmode (modep : Pointer) : Lib Int := do storeModes modep "__iso_modes"; return 0

def setModes (rounding decimalRounding : Direction) : Lib Unit := do
  if rounding ≠ .toNearest || decimalRounding ≠ .toNearest then checkAccess
  onThread (Machine.modifyThread fun thread => { thread with environment := { thread.environment with rounding, decimalRounding } })

/-- C23 7.6.6.5 -/
def fesetmode (modep : Pointer) : Lib Int := do
  let (rounding, decimalRounding) ← if isDefault modep then pure (.toNearest, .toNearest) else loadModes modep "__iso_modes"
  setModes rounding decimalRounding
  return 0

/-- C23 7.6.7.2 -/
def fegetenv (envp : Pointer) : Lib Int := do
  storeMember envp "__iso_environment" "__iso_flags" (.integer (← currentFlags))
  storeModes envp "__iso_environment"
  return 0

/-- C23 7.6.7.3 -/
def feholdexcept (envp : Pointer) : Lib Int := do
  let _ ← fegetenv envp
  modifyFlags fun _ => 0
  return 0

/-- C23 7.6.7.4 -/
def fesetenv (envp : Pointer) : Lib Int := do
  if isDefault envp then
    setModes .toNearest .toNearest
    modifyFlags fun _ => 0
  else
    let .integer flags ← loadMember envp "__iso_environment" "__iso_flags" | unsupported "7.6.7.4" 2
    let (rounding, decimalRounding) ← loadModes envp "__iso_environment"
    setModes rounding decimalRounding
    modifyFlags fun _ => flags.toNat
  return 0

/-- C23 7.6.7.5 -/
def feupdateenv (envp : Pointer) : Lib Int := do
  let raised ← currentFlags
  let _ ← fesetenv envp
  modifyFlags (Nat.lor · raised)
  return 0

/-- FLT_ROUNDS (C23 5.3.5.3.3p23): 1 to the nearest, 0 toward zero, 2 upward, 3 downward. -/
def rounds : Lib Int := do
  return match (← environment).rounding with
    | .towardZero => 0
    | .toNearest => 1
    | .upward => 2
    | .downward => 3
    | .toNearestFromZero => 4

/-! ## By their names -/

/-- What a function for each type is called, by its suffix. -/
def forTypes {α : Type} [Callable α] (name : String) (own : FloatingType → α) : List Entry := suffixes.map fun (suffix, type) => entry (name ++ suffix) (own type)

/-- The type of the second argument of `nexttoward` (C23 7.12.12.4p2). -/
def widestBeside (type : FloatingType) : FloatingType := if type.isDecimal then .decimal128 else .longDouble

def entries : List Entry :=
  (unaries.flatMap fun (name, f, wanted) => forTypes name (unary f wanted)) ++ (binaries.flatMap fun (name, f, wanted) => forTypes name (binary f wanted))
    ++ (integerPowers.flatMap fun (name, f, wanted) => forTypes name (integerPower f wanted)) ++ forTypes "frexp" frexp ++ forTypes "ilogb" (ilogb .int) ++ forTypes "llogb" (ilogb .long) ++ forTypes "logb" logb
    ++ forTypes "ldexp" scalbn ++ forTypes "scalbn" scalbn ++ forTypes "scalbln" scalbn ++ forTypes "modf" modf ++ forTypes "fabs" fabs ++ forTypes "copysign" copysign ++ forTypes "sqrt" sqrt
    ++ forTypes "ceil" (integral (some .upward) false) ++ forTypes "floor" (integral (some .downward) false) ++ forTypes "trunc" (integral (some .towardZero) false) ++ forTypes "round" (integral (some .toNearestFromZero) false)
    ++ forTypes "roundeven" (integral (some .toNearest) false) ++ forTypes "nearbyint" (integral none false) ++ forTypes "rint" (integral none true) ++ forTypes "lrint" (toWhole none true .long "7.12.10.5")
    ++ forTypes "llrint" (toWhole none true .longLong "7.12.10.5") ++ forTypes "lround" (toWhole (some .toNearestFromZero) false .long "7.12.10.7") ++ forTypes "llround" (toWhole (some .toNearestFromZero) false .longLong "7.12.10.7")
    ++ forTypes "fromfp" (fromfp true false) ++ forTypes "ufromfp" (fromfp false false) ++ forTypes "fromfpx" (fromfp true true) ++ forTypes "ufromfpx" (fromfp false true) ++ forTypes "fmod" (remainderOf false)
    ++ forTypes "remainder" (remainderOf true) ++ forTypes "remquo" remquo ++ forTypes "nan" nan ++ forTypes "nextafter" (fun type => nextafter type type) ++ forTypes "nexttoward" (fun type => nextafter type (widestBeside type))
    ++ forTypes "nextup" (nextTo true) ++ forTypes "nextdown" (nextTo false) ++ forTypes "canonicalize" canonicalize ++ forTypes "fdim" fdim ++ forTypes "fmax" (extremeOf true false true) ++ forTypes "fmin" (extremeOf false false true)
    ++ forTypes "fmaximum" (extremeOf true false false) ++ forTypes "fminimum" (extremeOf false false false) ++ forTypes "fmaximum_mag" (extremeOf true true false) ++ forTypes "fminimum_mag" (extremeOf false true false)
    ++ forTypes "fmaximum_num" (extremeOf true false true) ++ forTypes "fminimum_num" (extremeOf false false true) ++ forTypes "fmaximum_mag_num" (extremeOf true true true) ++ forTypes "fminimum_mag_num" (extremeOf false true true)
    ++ forTypes "fma" fma ++ forTypes "quantize" quantize ++ forTypes "samequantum" samequantum ++ forTypes "quantum" quantum ++ forTypes "llquantexp" llquantexp ++ forTypes "totalorder" (totalorder false)
    ++ forTypes "totalordermag" (totalorder true) ++ forTypes "getpayload" getpayload ++ forTypes "setpayload" (setpayload false) ++ forTypes "setpayloadsig" (setpayload true)
    ++ (narrowings.flatMap fun (front, behind, type) =>
      [entry (front ++ "add" ++ behind) (narrowed add type), entry (front ++ "sub" ++ behind) (narrowed subtract type), entry (front ++ "mul" ++ behind) (narrowed multiply type), entry (front ++ "div" ++ behind) (narrowed divide type),
        entry (front ++ "fma" ++ behind) (fma type), entry (front ++ "sqrt" ++ behind) (sqrt type)])
    ++ forTypes "__iso_fpclassify" (fun type (x : Number) => (return kindOf ((← profile).format type) x : Lib Int))
    ++ (tests.flatMap fun (name, clause, holds) => forTypes ("__iso_" ++ name) fun type (x : Number) => (do truth clause (holds ((← profile).format type) x) : Lib Int))
    ++ (comparisons.flatMap fun (name, holds) => forTypes ("__iso_" ++ name) (compared holds)) ++ forTypes "__iso_iseqsig" iseqsig
    ++ [entry "feclearexcept" feclearexcept, entry "fegetexceptflag" fegetexceptflag, entry "feraiseexcept" feraiseexcept, entry "fesetexcept" feraiseexcept, entry "fesetexceptflag" fesetexceptflag,
      entry "fetestexceptflag" fetestexceptflag, entry "fetestexcept" fetestexcept, entry "fegetmode" fegetmode, entry "fegetround" fegetround, entry "fe_dec_getround" fe_dec_getround, entry "fesetmode" fesetmode,
      entry "fesetround" (setRound false), entry "fe_dec_setround" (setRound true), entry "fegetenv" fegetenv, entry "feholdexcept" feholdexcept, entry "fesetenv" fesetenv, entry "feupdateenv" feupdateenv, entry "__iso_rounds" rounds]

end IsoC.Library.Math
