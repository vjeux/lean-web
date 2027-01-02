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

/-- The format of a type, with the direction that is set. -/
def placeOf (type : FloatingType) : Lib Elementary.Place := do
  return ⟨(← profile).format type, ← modeFor type.isDecimal⟩

/-- The same for a function that C23 doesn't bind to an operation of ISO/IEC 60559: whether it honors the direction is up to the implementation (C23 F.10.1p13). -/
def placeOfOwn (type : FloatingType) : Lib Elementary.Place := do
  let place ← placeOf type
  return if (← profile).library.mathHonorsDirection then place else { place with mode := { place.mode with direction := .toNearest } }

/-- The same decimal number with a quantum exponent that is as near as possible to the preferred one, where it is exact (C23 5.3.5.3.4p9/5, 5.3.5.3.4p10/1, 5.3.5.3.4p10/2). -/
def withQuantum (format : Format) (wanted : Int) (answer : Answer) : Answer :=
  match answer.value with
  | .finite s c q =>
    if format.base ≠ 10 || answer.flags.inexact then answer
    else let (c, q) := preferred format wanted c q; { answer with value := .finite s c q }
  | _ => answer

/-- The same where the preferred exponent is unspecified, since its formula has no value (C23 5.3.5.3.4p10/3): any one that the number can have. -/
def withAnyQuantum (format : Format) (answer : Answer) : Lib Answer := do
  match answer.value with
  | .finite _ c q =>
    if format.base ≠ 10 || answer.flags.inexact then return answer
    let least := if c = 0 then format.leastQuantum else max format.leastQuantum (q - (format.precision - Floating.digits 10 c))
    let zeros := ((List.range format.precision).takeWhile fun i => c % 10 ^ (i + 1) = 0).length
    let greatest := if c = 0 then format.greatestQuantum else min format.greatestQuantum (q + zeros)
    let wanted := least + (← ask "5.3.5.3.4" 10 ((greatest - least).toNat + 1))
    return withQuantum format wanted answer
  | _ => return answer

/-- An error of a mathematical function, as the implementation says it: by `errno`, by an exception, or by both (C23 7.12.2p2/4, 7.12.2p3/3, 7.12.2p5/4, 7.12.2p5/5, 7.12.2p6/3). Where it doesn't say that it sets `errno`, a function can do
so all the same (C23 7.12.2p7/1, 7.12.2p1/2, 7.12.2p4/1, 7.12.2p4/3, 7.12.2p7/2, F.10.1p7, F.10.1p12). -/
def report (trouble : Floating.Trouble) (flags : Exceptions) : Lib Unit := do
  let library := (← profile).library
  let name? := match trouble with
    | .domain => some "EDOM"
    | .pole => some "ERANGE"
    | .none => if flags.overflow || (flags.underflow && library.underflowSetsErrno) then some "ERANGE" else none
  if let some name := name? then
    if library.mathSetsErrno || (← ask "7.12.2" 7 2) = 1 then fail name
  let isIec60559 := (← profile).floating.isIec60559
  -- With Annex F every function raises what it says (C23 F.10.1p5, F.10.1p7 to F.10.1p9).
  if library.mathRaises || isIec60559 then raise { flags with underflow := flags.underflow && (library.underflowRaises || isIec60559) }

/-- A domain error of a function whose result isn't a floating-point number. -/
def reportDomain : Lib Unit := report .domain { invalid := true }

/-- The functions of one argument that are symmetric, and those that are antisymmetric, so that f(−x) is f(x) in every direction of rounding, or −f(x) where the direction has no side (C23 F.10.1p3/1, F.10.1p3/2). -/
def evenFunctions : List String := ["cos", "cospi", "cosh"]
def oddFunctions : List String := ["sin", "tan", "asin", "atan", "sinpi", "tanpi", "asinpi", "atanpi", "sinh", "tanh", "asinh", "atanh", "erf", "cbrt"]

/-- What a function returns, and what it says about errors (C23 7.12.2). How near a result is to the exact one is up to the implementation (C23 5.3.5.3.3p20): so many units more or less. Whether a function raises “inexact” is open (C23
F.10.1p10, F.10.1p3/3, F.10.1p4/3), which matters only where a program may look at it. -/
def given (type : FloatingType) (answer : Answer) (isExact : Bool := false) : Lib Number := do
  let profile ← profile
  let library := profile.library
  let here ← read
  let answer := library.ofError here.name here.numbers answer
  -- C23 7.12.2p2/3
  let answer := if library.isSignalingError && here.numbers.any (·.isSignaling) then { answer with trouble := .domain } else answer
  let flags := answer.flags
  let isOpen := !isExact && flags.inexact && !flags.overflow && !flags.underflow && here.pragmas.accesses
  let isQuiet ← if isOpen then ask "F.10.1" 10 2 else pure 0
  -- Nor does the annex say whether one raises “underflow” for a result that isn't tiny (C23 F.10.1p11); only for those that are near to that it can matter.
  let isNear : Bool := match answer.value with
    | .finite _ c q => c ≠ 0 && Floating.digits (profile.format type).base c + q ≤ (profile.format type).least
    | _ => false
  let isSpurious ← if isOpen && isNear then ask "F.10.1" 11 2 else pure 0
  report answer.trouble { flags with inexact := flags.inexact && isQuiet = 0 }
  if library.mathRaises && isSpurious = 1 then raise { underflow := true }
  if isExact || !flags.inexact || library.accuracy = 0 then return answer.value
  let format := profile.format type
  -- In units away from zero, so that a function with a symmetry is as far from both results.
  let moved (distance : Int) : Number := (List.range distance.natAbs).foldl (fun x _ => if (0 < distance) = x.isNegative then nextDown format x else nextUp format x) answer.value
  let fresh : Lib Int := return (← ask "5.3.5.3.3" 20 (2 * library.accuracy + 1)) - library.accuracy
  let isOf (names : List String) : Bool := names.any fun own => own ++ Headers.suffixOf type = here.name
  let direction ← directionFor type.isDecimal
  let isSymmetric := isOf evenFunctions || (isOf oddFunctions && direction ≠ .upward && direction ≠ .downward) || isOf ["atan2", "atan2pi"]
  if !isSymmetric || !profile.floating.isIec60559 then return moved (← fresh)
  let key := (here.name, here.numbers.zipIdx.map fun (x, i) => if i = 0 then x.withSign false else x)
  match (← data).distances.lookup key with
  | some distance => return moved distance
  | none =>
    let distance ← fresh
    modifyData fun data => { data with distances := (key, distance) :: data.distances }
    return moved distance

/-- A result of an operation of ISO/IEC 60559 (C23 F.3, F.10.1p6): one that is invalid is a domain error, and one that divides by zero a pole error. -/
def operation (type : FloatingType) (own : Number × Exceptions) : Lib Number := do
  given type ⟨own.1, own.2, if own.2.invalid then .domain else if own.2.divideByZero then .pole else .none⟩ true

/-- The quantum exponent of an argument (C23 5.3.5.3.4p8). -/
def quantumOf : Number → Int
  | .finite _ _ q => q
  | _ => 0

/-- An object that a function gives a number to. -/
def storeNumber (pointer : Pointer) (type : FloatingType) (x : Number) : Lib Unit := store pointer (.floating type) (.floating x)

/-- An object of type `int` gets any value, by this paragraph. -/
def storeAny (pointer : Pointer) (place : Place) : Lib Unit := do
  let integers := (← profile).integers
  store pointer .int (.integer (integers.least .int + (← ask place.clause place.paragraph (2 ^ integers.width .int))))

/-! ## Functions of one or two real numbers -/

/-- What computes a function of one number, and one of two. -/
abbrev Unary := Elementary.Place → Number → Answer
abbrev Binary := Elementary.Place → Number → Number → Answer

/-- The quantum exponent of an argument; those of an infinity and of a NaN are no numbers. -/
def quantumOf? : Number → Option Int
  | .finite _ _ q => some q
  | _ => none

/-- The functions of C23 7.12.5 to 7.12.9, F.3p20/5 to F.3p20/43, 5.3.5.3.4p11/29, 5.3.5.3.4p11/41, 5.3.5.3.4p11/42 with one argument, with the preferred quantum exponent of each. -/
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

/-- Those with two (C23 5.3.5.3.4p11/30, 5.3.5.3.4p11/31, 5.3.5.3.4p11/39). -/
def binaries : List (String × Binary × (Elementary.Place → Number → Number → Int)) :=
  [("atan2", (Elementary.atan2 · false), fun _ _ _ => 0), ("atan2pi", (Elementary.atan2 · true), fun _ _ _ => 0), ("hypot", Elementary.hypot, fun _ x y => min (quantumOf x) (quantumOf y)),
    ("pow", Elementary.pow, fun place x y => scaled place y (quantumOf x)), ("powr", Elementary.powr, fun place x y => scaled place y (quantumOf x))]

/-- Those with a whole number: C23 7.12.8.2, 7.12.8.6 and 7.12.8.8, 5.3.5.3.4p11/37, 5.3.5.3.4p11/38, 5.3.5.3.4p11/40. -/
def integerPowers : List (String × (Elementary.Place → Number → Int → Answer) × (Int → Int → Int)) :=
  [("compoundn", Elementary.compoundn, fun q n => n * min 0 q), ("pown", Elementary.pown, fun q n => n * q), ("rootn", Elementary.rootn, fun q n => q.fdiv n)]

def unary (f : Unary) (wanted : Int → Int) (type : FloatingType) (x : Number) : Lib Number := do
  let place ← placeOfOwn type
  -- A function whose preferred exponent is always 0 has that for every argument.
  match quantumOf? x with
  | some q => given type (withQuantum place.format (wanted q) (f place x))
  | none => given type (← if wanted 2 = 0 && wanted 6 = 0 then pure (withQuantum place.format 0 (f place x)) else withAnyQuantum place.format (f place x))

/-- A function of two numbers, with the quantum exponent that it prefers (C23 5.3.5.3.4p10). -/
def binary (f : Binary) (wanted : Elementary.Place → Number → Number → Int) (type : FloatingType) (x y : Number) : Lib Number := do
  let place ← placeOfOwn type
  let isAlwaysZero := (← read).name.startsWith "atan2"
  given type (← if isAlwaysZero || (x.isFinite && y.isFinite) then pure (withQuantum place.format (wanted place x y) (f place x y)) else withAnyQuantum place.format (f place x y))

/-- The same for a number and an integer. -/
def integerPower (f : Elementary.Place → Number → Int → Answer) (wanted : Int → Int → Int) (type : FloatingType) (x : Number) (n : Int) : Lib Number := do
  let place ← placeOfOwn type
  match quantumOf? x with
  | some q => given type (withQuantum place.format (wanted q n) (f place x n))
  | none => given type (← withAnyQuantum place.format (f place x n))

/-! ## Parts of a number -/

/-- The exponent that a finite number has when its first digit stands in front of the point (C23 7.12.7.17p2). -/
def exponentOf (format : Format) (c : Nat) (q : Int) : Int := q + digits format.base c - 1

/-- C23 7.12.7.7, F.10.4.7, 7.12.7.7p2/1 to 7.12.7.7p2/3, 7.12.7.7p3/2, 7.12.7.7p3/3, F.10.4.7p1/1 to F.10.4.7p1/3, F.10.4.7p2, F.10.4.7p3, H.11.3p2, 5.3.5.3.4p11/34 -/
def frexp (type : FloatingType) (value : Number) (p : Pointer) : Lib Number := do
  let format := (← profile).format type
  match value with
  | .finite s c q =>
    if c = 0 then store p .int (.integer 0); return value
    let length := digits format.base c
    -- C23 7.12.7.7p3/1
    if !(← profile).integers.represents .int (q + length) then storeAny p ⟨"7.12.7.7", 3⟩ else store p .int (.integer (q + length))
    return (round format {} (-length) ⟨s, c, -length, false⟩).1
  | .infinity _ => storeAny p ⟨"F.10.4.7", 1⟩; return value
  | .nan .. =>
    storeAny p ⟨"F.10.4.7", 1⟩
    operation type (propagate (← modeFor type.isDecimal) [value])

/-- C23 7.12.7.8 and 7.12.7.10, F.10.4.8, 7.12.7.8p2/1 to 7.12.7.8p2/3, 7.12.7.8p3, 7.12.7.10p2/1 to 7.12.7.10p2/4, 7.12.7.10p3, F.10.4.8p1, F.10.4.8p3, F.10.4.10p1 -/
def ilogb (result : IntegerType) (type : FloatingType) (x : Number) : Lib Int := do
  let profile ← profile
  let (least, greatest) := (profile.integers.least result, profile.integers.greatestOf result)
  let wrong (n : Int) : Lib Int := do
    reportDomain
    return n
  match x with
  | .finite _ c q =>
    if c = 0 then return ← wrong least
    let n := exponentOf (profile.format type) c q
    -- C23 7.12.7.8p2/4, F.10.4.8p2
    if profile.integers.represents result n then return n else wrong (least + (← ask (if result = .int then "7.12.7.8" else "7.12.7.10") 2 (2 ^ profile.integers.width result)))
  | .infinity _ => wrong greatest
  | .nan .. => wrong least

/-- C23 7.12.7.17, F.10.4.17, 7.12.7.17p2/1 to 7.12.7.17p2/5, 7.12.7.17p3, F.3p1/32, F.10.4.17p1/1, F.10.4.17p1/2, F.10.4.17p2, H.11.3p4, 5.3.5.3.4p11/7 -/
def logb (type : FloatingType) (x : Number) : Lib Number := do
  let place ← placeOf type
  match x with
  | .finite _ c q => given type (if c = 0 then Elementary.poleError true else Elementary.whole place (exponentOf place.format c q)) true
  | .infinity _ => return .infinity false
  | .nan .. => operation type (propagate place.mode [x])

/-- x times the base to a whole number (C23 7.12.7.9, 7.12.7.19, F.10.4.19, 7.12.7.9p2/1, 7.12.7.9p2/2, 7.12.7.9p3, 7.12.7.19p2/1, 7.12.7.19p2/2, 7.12.7.19p3, F.3p1/31, F.10.4.9p1, F.10.4.19p1/1 to F.10.4.19p1/3, F.10.4.19p2, H.11.3p3,
H.11.3p5, 5.3.5.3.4p11/5, 5.3.5.3.4p11/6). -/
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

/-- C23 7.12.7.18, F.10.4.18, 7.12.7.18p2/1, 7.12.7.18p2/2, 7.12.7.18p3, F.10.4.18p1/1 to F.10.4.18p1/3, F.10.4.18p2, 5.3.5.3.4p11/32, 5.3.5.3.4p11/33 -/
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

/-- C23 7.12.8.3: also of a NaN that signals nothing but the sign changes (C23 F.10.5.3p2/1, F.10.5.3p2/2, 7.12.8.3p2, 7.12.8.3p3, F.3p1/50, F.10.5.3p1/1, F.10.5.3p1/2, 5.3.5.3.4p11/22). -/
def fabs (_type : FloatingType) (x : Number) : Lib Number := return x.withSign false

/-- C23 7.12.12.1, F.10.9.1, 7.12.12.1p2/1, 7.12.12.1p3, F.3p1/51, F.10.9.1p1/1, F.10.9.1p1/2, 5.3.5.3.4p11/23 -/
def copysign (_type : FloatingType) (x y : Number) : Lib Number := return x.withSign y.isNegative

/-- C23 7.12.8.10, 7.12.8.10p2, 7.12.8.10p3, 7.12.15.7p2/1 to 7.12.15.7p2/4, 7.12.15.7p3, F.3p1/37 -/
def sqrt (type : FloatingType) (x : Number) : Lib Number := do
  let place ← placeOf type
  operation type (squareRoot place.format place.mode x)

/-! ## Whole numbers near one -/

/-- C23 7.12.10.1 to 7.12.10.4, 7.12.10.6, 7.12.10.8 and 7.12.10.9: only `rint` says that something was lost (C23 F.10.7.4p1, 7.12.10.1p2, 7.12.10.1p3, 7.12.10.2p2, 7.12.10.2p3, 7.12.10.3p2, 7.12.10.3p3, 7.12.10.4p2, 7.12.10.4p3,
7.12.10.6p2, 7.12.10.6p3, 7.12.10.8p2, 7.12.10.8p3, 7.12.10.9p2, 7.12.10.9p3, F.3p1/5 to F.3p1/9, F.3p8, F.10.7.1p1/1, F.10.7.1p1/2, F.10.7.1p2, F.10.7.2p1/1, F.10.7.2p1/2, F.10.7.2p2, F.10.7.3p1/1 to F.10.7.3p1/4, F.10.7.6p1/1,
F.10.7.6p1/2, F.10.7.6p2, F.10.7.8p1/1, F.10.7.8p1/2, F.10.7.8p2, F.10.7.9p1/1 to F.10.7.9p1/3, F.10.7.9p2). -/
def integral (direction : Option Direction) (isLoud : Bool) (type : FloatingType) (x : Number) : Lib Number := do
  let place ← placeOf type
  let (own, isInexact, flags) := toIntegral place.format place.mode (direction.getD place.mode.direction) x
  let own := (withQuantum place.format (max (quantumOf x) 0) ⟨own, {}, .none⟩).value
  operation type (own, { flags with inexact := isLoud && isInexact })

/-- C23 7.12.10.5 and 7.12.10.7. Outside of the range nobody knows the result, by the place that is given (C23 F.10.7.5p1/3, F.10.7.7p1/1, 7.12.10.5p2/1, 7.12.10.5p2/2, 7.12.10.5p3, 7.12.10.7p2/1, 7.12.10.7p2/2, 7.12.10.7p3, F.10.7.5p1/1,
F.10.7.5p1/2, F.10.7.5p1/4). -/
def toWhole (direction : Option Direction) (isLoud : Bool) (result : IntegerType) (place : Place) (type : FloatingType) (x : Number) : Lib Int := do
  let profile ← profile
  let integers := profile.integers
  let wrong : Lib Int := do
    reportDomain
    return integers.least result + (← ask place.clause place.paragraph (2 ^ integers.width result))
  match x with
  | .finite s c q =>
    let limit := 2 * integers.width result + 8
    if (limit : Int) < q then return ← wrong
    let (n, isInexact) := toInteger (profile.format type).base (direction.getD (← directionFor type.isDecimal)) s c q
    if !integers.represents result n then return ← wrong
    -- `lround` and `llround` may raise it, too (C23 F.10.7.7p1).
    if isInexact then
      if isLoud then raise { inexact := true }
      else if (← read).pragmas.accesses then
        if (← ask "F.10.7.7" 1 2) = 1 then raise { inexact := true }
    return n
  | _ => wrong

/-- C23 7.12.10.10 and 7.12.10.11, F.10.7.10 and F.10.7.11, 7.12.10.10p2/1 to 7.12.10.10p2/5, 7.12.10.10p2/7, 7.12.10.10p3, 7.12.10.11p2, 7.12.10.11p3, F.3p1/39 to F.3p1/41, F.10.7.10p1, F.10.7.10p2, F.10.7.11p1, F.10.7.11p2 -/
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

/-- What these three return for a divisor that is zero, where an implementation gives zero and no domain error, and Annex F doesn't ask for one (C23 7.12.11.1p3/2, 7.12.11.2p3/2, 7.12.11.3p3/2). -/
def overZero (type : FloatingType) (x y : Number) : Lib (Option Number) := do
  let profile ← profile
  return if y.isZero && !x.isNan && !profile.floating.isIec60559 && profile.library.dividesByZero then some (.zero (profile.format type) x.isNegative) else none

/-- C23 7.12.11.1 and 7.12.11.2, F.10.8.1 and F.10.8.2, 7.12.11.1p2, 7.12.11.1p3, 7.12.11.2p2, 7.12.11.2p3, F.3p1/22, F.10.8.1p1/1, F.10.8.1p1/3, F.10.8.1p2, F.10.8.2p1/1 to F.10.8.2p1/3, F.10.8.2p2 -/
def remainderOf (isNearest : Bool) (type : FloatingType) (x y : Number) : Lib Number := do
  if let some zero := ← overZero type x y then return zero
  let place ← placeOf type
  let (own, _, flags) := Floating.remainder place.format place.mode isNearest x y
  operation type (own, flags)

/-- C23 7.12.11.3: so many of the last bits of the quotient are stored, and nobody knows what is where there is none (C23 7.12.11.3p3/2, F.10.8.3p2, 7.12.11.3p2/1, 7.12.11.3p2/3, F.3p14/1, F.3p14/2, F.10.8.3p1, F.10.8.3p3, 7.12.11.3p3). -/
def remquo (type : FloatingType) (x y : Number) (quo : Pointer) : Lib Number := do
  let zero ← overZero type x y
  if let some zero := zero then
    storeAny quo ⟨"7.12.11.3", 3⟩
    return zero
  let place ← placeOf type
  let (own, n, flags) := Floating.remainder place.format place.mode true x y
  let kept := n.natAbs % 2 ^ (← profile).library.quotientBits
  if own.isNan then (if y.isZero then storeAny quo ⟨"7.12.11.3", 3⟩ else storeAny quo ⟨"F.10.8.3", 2⟩) else store quo .int (.integer (if n < 0 then -(kept : Int) else kept))
  operation type (own, flags)

/-! ## Next to a number -/

/-- C23 7.12.12.3 and 7.12.12.4, F.10.9.3. The second argument can have a wider type (C23 7.12.12.3p2/1 to 7.12.12.3p2/4, 7.12.12.3p3, 7.12.12.4p3, F.3p9, F.10.9.3p1/1, F.10.9.3p1/2, F.10.9.3p2, F.10.9.4p1, F.10.9.4p2). -/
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

/-- C23 7.12.12.5 and 7.12.12.6, F.10.9.5 and F.10.9.6, 7.12.12.5p2/1, 7.12.12.5p2/2, 7.12.12.5p3, 7.12.12.6p2/1, 7.12.12.6p2/2, 7.12.12.6p3, F.3p1/10, F.3p1/11, F.10.9.5p1/1, F.10.9.5p1/2, F.10.9.5p2/1, F.10.9.5p2/2, F.10.9.6p1/1,
F.10.9.6p1/2, F.10.9.6p2/1, F.10.9.6p2/2 -/
def nextTo (isUp : Bool) (type : FloatingType) (x : Number) : Lib Number := do
  let format := (← profile).format type
  operation type (if isUp then nextUp format x else nextDown format x, { invalid := x.isSignaling })

/-- C23 7.12.12.2, 7.12.12.2p2/1 to 7.12.12.2p2/4, 7.12.12.2p3/1, 7.12.12.2p3/2, F.10.9.2p2 -/
def nan (type : FloatingType) (tagp : Pointer) : Lib Number := do
  let tag := (← stringAt tagp).map (·.toNat)
  let isSequence := tag.all fun c => Locale.isAlnum c || c = 95
  return (numberOf ((← profile).format type) (← modeFor type.isDecimal) false (.nan (if isSequence then tag else []))).1

/-- C23 7.12.12.7, F.10.9.7, 7.12.12.7p2/1 to 7.12.12.7p2/3, 7.12.12.7p3/1, 7.12.12.7p3/2, F.3p1/43, F.10.9.7p1/1, F.10.9.7p1/2, 5.3.5.3.4p11/19 -/
def canonicalize (type : FloatingType) (cx x : Pointer) : Lib Int := do
  let .floating own ← load x (.floating type) | unsupported "7.12.12.7" 2
  if own.isSignaling then raise { invalid := true }
  storeNumber cx type own.quiet
  return 0

/-! ## Greater and less -/

/-- C23 7.12.13.1, 7.12.13.1p2/1 to 7.12.13.1p2/3, 7.12.13.1p3, 5.3.5.3.4p11/28 -/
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

/-- C23 7.12.13.2 to 7.12.13.11, F.10.10.2 to F.10.10.5. `prefersNumber` where a NaN beside a number is as if it weren't there (C23 7.12.13.2p2, 7.12.13.2p3, 7.12.13.3p2, 7.12.13.3p3, 7.12.13.4p2/1, 7.12.13.4p2/3, 7.12.13.4p3, 7.12.13.5p2/1
to 7.12.13.5p2/3, 7.12.13.5p3, 7.12.13.6p2/1, 7.12.13.6p2/2, 7.12.13.6p3, 7.12.13.7p2/1, 7.12.13.7p2/2, 7.12.13.7p3, 7.12.13.8p2/1 to 7.12.13.8p2/3, 7.12.13.8p3, 7.12.13.9p2/1 to 7.12.13.9p2/3, 7.12.13.9p3, 7.12.13.10p2/1 to 7.12.13.10p2/3,
7.12.13.10p3, 7.12.13.11p2/1 to 7.12.13.11p2/3, 7.12.13.11p3, F.3p1/23 to F.3p1/30, F.3p3/1, F.3p3/2, F.10.10.2p1, F.10.10.2p2, F.10.10.2p3/1, F.10.10.2p3/2, F.10.10.3p1, F.10.10.3p2, F.10.10.4p1/1, F.10.10.4p1/2, F.10.10.5p1/1 to
F.10.10.5p1/3, 5.3.5.3.4p11/4). -/
def extremeOf (isMaximum isBySize prefersNumber : Bool) (type : FloatingType) (x y : Number) (isOld : Bool := false) : Lib Number := do
  let place ← placeOf type
  let flags : Exceptions := { invalid := x.isSignaling || y.isSignaling }
  -- For a NaN that signals `fmax` and `fmin` have no rule of their own. As every function that raises “invalid” they return a NaN (C23 F.2.2p4), but the body that the annex shows for them returns the number (C23 F.10.10.2p3).
  let prefersNumber : Bool ← if isOld && flags.invalid && !(x.isNan && y.isNan) then pure (decide ((← ask "F.10.10.2" 3 2) = 0)) else pure prefersNumber
  let own :=
    if x.isNan || y.isNan then
      if prefersNumber && !(x.isNan && y.isNan) then (if x.isNan then y else x) else (propagate place.mode [x, y]).1
    else extreme place.format.base isMaximum isBySize x y
  -- A NaN that signals is no domain error here (C23 7.12.2p2/3).
  raise flags
  return own

/-! ## Operations with one rounding -/

/-- C23 7.12.14.1 and 7.12.15: the arguments have the type of their own, and the result is rounded once to that of the function (C23 7.12.14.1p2/1 to 7.12.14.1p2/3, 7.12.14.1p3, 7.12.15.6p2/1 to 7.12.15.6p2/3, 7.12.15.6p3, F.3p1/38). -/
def fma (type : FloatingType) (x y z : Number) : Lib Number := do
  let place ← placeOf type
  let (own, flags) := fusedMultiplyAdd place.format place.mode x y z
  -- C23 F.10.11.1p1/2
  let isOpen := isOpenProduct x y z && (← read).pragmas.accesses
  if isOpen then
    if (← ask "F.10.11.1" 1 2) = 1 then raise { invalid := true }
  operation type (own, flags)

/-- C23 7.12.15.2p2/1 to 7.12.15.2p2/4, 7.12.15.2p3, 7.12.15.3p2/1 to 7.12.15.3p2/4, 7.12.15.3p3, 7.12.15.4p2/1 to 7.12.15.4p2/4, 7.12.15.4p3, 7.12.15.5p2/1 to 7.12.15.5p2/5, 7.12.15.5p3, F.3p13/3, F.3p13/4, F.10.12p1/1, F.10.12p1/2,
F.10.12p2 -/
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

/-- C23 7.12.16.1, 7.12.16.1p2/1 to 7.12.16.1p2/6, 7.12.16.1p3, F.3p1/15, 5.3.5.3.4p11/24 -/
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

/-- C23 7.12.16.2, 7.12.16.2p2/1 to 7.12.16.2p2/3, F.3p1/16, 7.12.16.2p3 -/
def samequantum (_type : FloatingType) (x y : Number) : Lib Int := do
  let isSame : Bool := match x, y with
    | .finite _ _ q, .finite _ _ q' => q == q'
    | .infinity _, .infinity _ | .nan .., .nan .. => true
    | _, _ => false
  if isSame then notZero "7.12.16.2" 3 else return 0

/-- C23 7.12.16.3, 7.12.16.3p2/1, 7.12.16.3p2/2, 7.12.16.3p3, F.3p1/17, 5.3.5.3.4p11/25 -/
def quantum (type : FloatingType) (x : Number) : Lib Number := do
  match x with
  | .finite _ _ q => return .finite false 1 q
  | .infinity _ => return .infinity false
  | .nan .. => operation type (propagate (← modeFor true) [x])

/-- C23 7.12.16.4, 7.12.16.4p2/1, 7.12.16.4p2/2, 7.12.16.4p3, F.3p19 -/
def llquantexp (_type : FloatingType) (x : Number) : Lib Int := do
  match x with
  | .finite _ _ q => return q
  | _ =>
    reportDomain
    return (← profile).integers.least .longLong

/-! ## Which kind of number, and which order -/

/-- The kinds by the numbers of our header (C23 7.12.1p12, 7.12.4.1p1/1 to 7.12.4.1p1/4, 7.12.4.2p2/1, 7.12.4.2p3, F.3p1/73). -/
def kindOf (format : Format) : Number → Int
  | .nan .. => 0
  | .infinity _ => 1
  | .finite _ c q => if c = 0 then 2 else if exponentOf format c q < format.least - 1 then 3 else 4

/-- Some number that isn't 0, where a property holds (C23 7.12.4). -/
def truth (clause : String) (holds : Bool) : Lib Int := do
  if holds then notZero clause 3 else return 0

/-- C23 7.12.4.3 to 7.12.4.11. None raises an exception, also not for a NaN that signals (C23 7.12.4.3p2/1, 7.12.4.3p3, 7.12.4.4p2/1, 7.12.4.4p3, 7.12.4.5p2/1, 7.12.4.5p3, 7.12.4.6p2/1, 7.12.4.6p3, 7.12.4.7p2/1, 7.12.4.7p3, 7.12.4.8p2/1,
7.12.4.8p3, 7.12.4.9p2, 7.12.4.9p3, 7.12.4.10p2/1, 7.12.4.10p3, 7.12.4.11p2/1, 7.12.4.11p3, F.3p1/74 to F.3p1/82, F.3p6/1, F.3p6/2, F.3p7/1, F.3p7/2). -/
def tests : List (String × String × (Format → Number → Bool)) :=
  [("iscanonical", "7.12.4.3", fun _ _ => true), ("isfinite", "7.12.4.4", fun _ x => x.isFinite), ("isinf", "7.12.4.5", fun _ x => x.isInfinite), ("isnan", "7.12.4.6", fun _ x => x.isNan),
    ("isnormal", "7.12.4.7", fun format x => kindOf format x = 4), ("signbit", "7.12.4.8", fun _ x => x.isNegative), ("issignaling", "7.12.4.9", fun _ x => x.isSignaling),
    ("issubnormal", "7.12.4.10", fun format x => kindOf format x = 3), ("iszero", "7.12.4.11", fun _ x => x.isZero)]

/-- C23 7.12.18.2 to 7.12.18.7, 7.12.18.2p2/1 to 7.12.18.2p2/3, 7.12.18.2p3, 7.12.18.3p2/1 to 7.12.18.3p2/3, 7.12.18.3p3, 7.12.18.4p2/1 to 7.12.18.4p2/3, 7.12.18.4p3, 7.12.18.5p2/1 to 7.12.18.5p2/3, 7.12.18.5p3, 7.12.18.6p2/1 to
7.12.18.6p2/3, 7.12.18.6p3, 7.12.18.7p2/1, 7.12.18.7p2/2, 7.12.18.7p3, F.3p1/64 to F.3p1/72: a NaN that doesn't signal raises nothing. -/
def comparisons : List (String × (Option Ordering → Bool)) :=
  [("isgreater", (· = some .gt)), ("isgreaterequal", fun o => o = some .gt || o = some .eq), ("isless", (· = some .lt)), ("islessequal", fun o => o = some .lt || o = some .eq),
    ("islessgreater", fun o => o = some .lt || o = some .gt), ("isunordered", (· = none))]

/-- Whether two numbers have a relation. Only a signaling NaN raises “invalid” (C23 7.12.18.1p1). -/
def compared (holds : Option Ordering → Bool) (type : FloatingType) (x y : Number) : Lib Int := do
  if x.isSignaling || y.isSignaling then raise { invalid := true }
  return if holds (compareNumbers ((← profile).format type).base x y) then 1 else 0

/-- C23 7.12.18.8, 7.12.18.8p2/1, 7.12.18.8p2/2, 7.12.18.8p3, F.3p1/54, F.3p1/59, F.10.15.2p1 -/
def iseqsig (type : FloatingType) (x y : Number) : Lib Int := do
  if x.isNan || y.isNan then
    reportDomain
  return if compareNumbers ((← profile).format type).base x y = some .eq then 1 else 0

/-- The order of ISO/IEC 60559 in which every number has its place (C23 F.10.13.2): a negative NaN, −∞, negative numbers, −0, +0, positive ones, +∞, and a positive NaN; of NaNs one that signals is nearer to the numbers, and then that with
the lower payload. Of two forms of one decimal number that with the lower exponent is nearer to zero (C23 F.10.13.2p2/1, F.10.13.2p2/2). -/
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

/-- C23 F.10.13.2 and F.10.13.3, F.3p1/84, F.3p1/85, F.10.13.2p2/3, F.10.13.2p3, F.10.13.3p2/1 to F.10.13.3p2/3, F.10.13.3p3 -/
def totalorder (isBySize : Bool) (type : FloatingType) (x y : Pointer) : Lib Int := do
  let clause := if isBySize then "F.10.13.3" else "F.10.13.2"
  let .floating a ← load x (.floating type) | unsupported clause 2
  let .floating b ← load y (.floating type) | unsupported clause 2
  let (a, b) := if isBySize then (a.withSign false, b.withSign false) else (a, b)
  truth clause (isInOrder ((← profile).format type).base a b)

/-- C23 F.10.14.2, F.3p1/12, F.10.14.2p2/1 to F.10.14.2p2/3, F.10.14.2p3 -/
def getpayload (type : FloatingType) (x : Pointer) : Lib Number := do
  let .floating own ← load x (.floating type) | unsupported "F.10.14.2" 2
  let place ← placeOf type
  match own with
    | .nan _ _ payload => return (Elementary.whole place payload).value
    -- C23 5.3.5.3.4p11/36
    | _ => return (← withAnyQuantum place.format (Elementary.whole place (-1))).value

/-- C23 F.10.14.3 and F.10.14.4. A payload has to fit beside the bit that tells the two kinds apart, and that of a NaN that signals isn't 0 (C23 F.3p1/13, F.3p1/14, F.10.14.3p2/1, F.10.14.3p2/2, F.10.14.3p3, F.10.14.4p2/1, F.10.14.4p2/2,
F.10.14.4p3, 5.3.5.3.4p11/35). -/
def setpayload (isSignaling : Bool) (type : FloatingType) (res : Pointer) (pl : Number) : Lib Int := do
  let profile ← profile
  let format := profile.format type
  let clause := if isSignaling then "F.10.14.4" else "F.10.14.3"
  let limit := if format.base = 2 then 2 ^ (format.precision - 2) else 10 ^ (format.precision - 1)
  let payload? : Option Nat := match pl with
    | .finite s c q =>
      let (a, b) := fraction format.base c q
      if (s && c ≠ 0) || a % b ≠ 0 || limit ≤ a / b || (isSignaling && a = 0) || profile.floating.refusesPayload format pl then none else some (a / b)
    | _ => none
  match payload? with
  | some payload => storeNumber res type (.nan false isSignaling payload); return 0
  | none => storeNumber res type (.zero format); notZero clause 3

/-- The names of the functions of <math.h> and <complex.h>. -/
def names : Std.HashSet String :=
  Std.HashSet.ofList ((Headers.prototypes.filter fun own => own.header = "math.h" || own.header = "complex.h").map (·.name))

/-- The arguments of a function of <math.h> or <complex.h> as it takes them: where an implementation doesn't say that every NaN that signals is heard, it can take one as a quiet NaN (C23 F.2.2p3/3). Those that the annex says it of itself take it as it is. -/
def heard (name : String) (arguments : List (Value × Ty)) : Lib (List (Value × Ty)) := do
  let isSignaling (own : Value × Ty) : Bool := match own.1 with | .floating x => x.isSignaling | .complex x y => x.isSignaling || y.isSignaling | _ => false
  let isExplicit := ["fabs", "copysign", "canonicalize", "totalorder", "getpayload", "setpayload", "__iso_", "fmaximum_num", "fminimum_num", "fmaximum_mag_num", "fminimum_mag_num", "cimag", "conj", "cproj", "creal"].any fun front => name.startsWith front
  if !(← profile).floating.signalsNans && arguments.any isSignaling && !isExplicit && names.contains name then
    if (← ask "F.2.2" 3 2) = 1 then return arguments.map fun (own, type) => (match own with | .floating x => .floating x.quiet | .complex x y => .complex x.quiet y.quiet | _ => own, type)
  return arguments

/-! ## <fenv.h> -/

/-- The exceptions by the bits of our header (C23 7.6.1p9). -/
def flagsOf (bits : Nat) : Exceptions := ⟨bits.testBit 0, bits.testBit 2, bits.testBit 3, bits.testBit 4, bits.testBit 5⟩
def bitsOf (flags : Exceptions) : Nat :=
  (if flags.invalid then 1 else 0) + (if flags.divideByZero then 4 else 0) + (if flags.overflow then 8 else 0) + (if flags.underflow then 16 else 0) + (if flags.inexact then 32 else 0)

/-- C23 7.6.5.1p1/3, 7.6.5.1p1/2 -/
def exceptions (excepts : Int) : Lib Nat := do
  if excepts < 0 || Nat.land excepts.toNat 61 ≠ excepts.toNat then undefined "7.6.5.1" 1
  return excepts.toNat

/-- C23 7.6.2p2: whoever looks at the flags, or changes the modes, has to say so by the pragma. -/
def checkAccess : Lib Unit := do
  if !(← read).pragmas.accesses then undefined "7.6.2" 2

/-- Where execution has come from a part that isn't for looking at the flags, nobody knows them until somebody has set them (C23 7.6.2p2/9). -/
def settleFlags (which : Nat) : Lib Unit := do
  let environment ← environment
  let open_ := Nat.land (bitsOf environment.unknown) which
  for bit in [1, 4, 8, 16, 32] do
    if Nat.land open_ bit ≠ 0 then
      let isSet := (← ask "7.6.2" 2 2) = 1
      onThread (Machine.modifyThread fun thread =>
        let own := thread.environment
        { thread with environment := { own with unknown := own.unknown.without (flagsOf bit), flags := if isSet then own.flags.union (flagsOf bit) else own.flags.without (flagsOf bit) } })

/-- The flags of `which` get other values, which don't rest on those that they have. -/
def setFlags (which value : Nat) : Lib Unit :=
  onThread (Machine.modifyThread fun thread =>
    let own := thread.environment
    { thread with environment := { own with isFound := false, unknown := own.unknown.without (flagsOf which), flags := (own.flags.without (flagsOf which)).union (flagsOf (Nat.land value which)) } })

/-- The status flags that are set, as bits. -/
def currentFlags (which : Nat := 61) : Lib Nat := do
  settleFlags which
  return bitsOf (← environment).flags

/-- C23 7.6.5.2, 7.6.5.2p2, 7.6.5.2p3/1, 7.6.5.2p3/2, F.3p1/86 -/
def feclearexcept (excepts : Int) : Lib Int := do
  let own ← exceptions excepts
  setFlags own 0
  return 0

/-- C23 7.6.5.3. Each flag is a bit of the number that is stored, as in the macros (C23 7.6.5.3p2/1), and that has in its upper byte which flags it is for (C23 7.6.5.6p2/2, 7.6.5.3p3/1, 7.6.5.3p3/2, F.3p1/91). -/
def fegetexceptflag (flagp : Pointer) (excepts : Int) : Lib Int := do
  let own ← exceptions excepts
  store flagp (.integer .unsignedShort) (.integer (Nat.land (← currentFlags own) own + 256 * own))
  return 0

/-- The flags in such an object, when it has all that are asked for (C23 7.6.5.6p2/2, 7.6.5.7p2/2). -/
def storedFlags (flagp : Pointer) (own : Nat) (clause : String) : Lib Nat := do
  let .integer stored ← load flagp (.integer .unsignedShort) | unsupported clause 2
  let (flags, which) := (stored.toNat % 256, stored.toNat / 256)
  if Nat.land which own ≠ own || Nat.land flags which ≠ flags then undefined clause 2
  return flags

/-- C23 7.6.5.5p2/1 to 7.6.5.5p2/3, 7.6.5.5p3/1, 7.6.5.5p3/2, F.3p1/87: only these flags, and nothing that raising them would bring. -/
def fesetexcept (excepts : Int) : Lib Int := do
  let own ← exceptions excepts
  setFlags own own
  return 0

/-- C23 7.6.5.4, 7.6.5.4p2/1, 7.6.5.4p2/2, 7.6.5.4p3/1, 7.6.5.4p3/2 -/
def feraiseexcept (excepts : Int) : Lib Int := do
  let own ← exceptions excepts
  -- C23 7.6.5.4p2/3
  let isMore := (← profile).library.raisesInexact && Nat.land own 24 ≠ 0
  let own := if isMore then Nat.lor own 32 else own
  setFlags own own
  return 0

/-- C23 7.6.5.6, 7.6.5.6p2/1, 7.6.5.6p2/3, 7.6.5.6p3/1, 7.6.5.6p3/2, F.3p1/90 -/
def fesetexceptflag (flagp : Pointer) (excepts : Int) : Lib Int := do
  let own ← exceptions excepts
  setFlags own (← storedFlags flagp own "7.6.5.6")
  return 0

/-- C23 7.6.5.7, 7.6.5.7p2/1, 7.6.5.7p2/3, 7.6.5.7p3, F.3p1/89 -/
def fetestexceptflag (flagp : Pointer) (excepts : Int) : Lib Int := do
  let own ← exceptions excepts
  return Nat.land (← storedFlags flagp own "7.6.5.7") own

/-- C23 7.6.5.8, 7.6.5.8p2/1, 7.6.5.8p2/2, 7.6.5.8p3, F.3p1/88 -/
def fetestexcept (excepts : Int) : Lib Int := do
  let own ← exceptions excepts
  checkAccess
  return Nat.land (← currentFlags own) own

/-- The directions by the numbers of our header (C23 7.6.1p13, 7.6.1p14, F.3p10/1). -/
def directions : List (Int × Direction) := [(0, .toNearest), (1024, .downward), (2048, .upward), (3072, .towardZero), (4096, .toNearestFromZero)]
/-- C23 F.3p18/1, F.3p18/2 -/
def decimalDirections : List (Int × Direction) := [(0, .toNearest), (1, .towardZero), (2, .upward), (3, .downward), (4, .toNearestFromZero)]

/-- C23 7.6.6.3p3 -/
def numberIn (all : List (Int × Direction)) (direction : Direction) : Int := ((all.find? (·.2 = direction)).map (·.1)).getD (-1)

/-- C23 7.6.6.3, 7.6.6.3p2, F.3p1/92 -/
def fegetround : Lib Int := do
  let found := numberIn directions (← environment).rounding
  if found < 0 then negative "7.6.6.3" 3 else return found
/-- C23 7.6.6.4, 7.6.6.4p2, 7.6.6.4p3 -/
def fe_dec_getround : Lib Int := do
  let found := numberIn decimalDirections (← environment).decimalRounding
  if found < 0 then negative "7.6.6.4" 3 else return found

/-- C23 7.6.6.6 and 7.6.6.7, 7.6.6.6p2/1, 7.6.6.6p2/2, 7.6.6.6p3, 7.6.6.7p2/1, 7.6.6.7p2/2, 7.6.6.7p4, F.3p1/93 -/
def setRound (isDecimal : Bool) (rnd : Int) : Lib Int := do
  let floating := (← profile).floating
  -- C23 F.3p10/2
  match ((if isDecimal then decimalDirections else directions).lookup rnd).filter fun own => isDecimal || own ≠ .toNearestFromZero || floating.hasTiesAway with
  -- C23 7.6.6.5p2/4, 7.6.6.6p3, 7.6.6.7p4
  | none => if isDecimal then notZero "7.6.6.7" 4 else notZero "7.6.6.6" 3
  | some direction =>
    if direction ≠ (if isDecimal then .toNearest else floating.usual) then checkAccess
    -- C23 7.6.6.7p3/1
    let isBoth := floating.sharesDirection
    onThread (Machine.modifyThread fun thread => { thread with environment := { thread.environment with
      isFound := false, decimalRounding := if isDecimal || isBoth then direction else thread.environment.decimalRounding, rounding := if !isDecimal || isBoth then direction else thread.environment.rounding } })
    return 0

/-- Whether a pointer is the one of `FE_DFL_ENV` and `FE_DFL_MODE` (C23 7.6.1p11, 7.6.1p17). -/
def isDefault (own : Pointer) : Bool := own.origin = .none && own.address = 2 ^ 64 - 1

/-- What a part of such an object has where the library has written it: nothing else is one that a program can hand over (C23 7.6.6.5p2/2, 7.6.7.4p2/2, 7.6.7.5p2/2). -/
def ofOurs (own : Pointer) (tag name : String) (place : String) : Lib Int := do
  let (at_, type) ← member own tag name
  let (number, offset) ← inMemory (Memory.locate at_ ((← types).size type))
  if (← inMemory (Memory.readBytes number offset ((← types).size type))).any (·.isOpen) then undefined place 2
  let .integer n ← loadMember own tag name | unsupported place 2
  return n

/-- The modes in an object of ours, from a member on. -/
def loadModes (own : Pointer) (tag : String) (place : String) : Lib (Direction × Direction) := do
  let some binary := directions.lookup (← ofOurs own tag "__iso_rounding" place) | undefined place 2
  let some decimal := decimalDirections.lookup (← ofOurs own tag "__iso_decimal" place) | undefined place 2
  return (binary, decimal)

/-- The modes go into an object of ours. -/
def storeModes (own : Pointer) (tag : String) : Lib Unit := do
  let environment ← environment
  storeMember own tag "__iso_rounding" (.integer (numberIn directions environment.rounding))
  storeMember own tag "__iso_decimal" (.integer (numberIn decimalDirections environment.decimalRounding))

/-- C23 7.6.6.2, 7.6.6.2p2, 7.6.6.2p3/1, 7.6.6.2p3/2, F.3p1/94 -/
def fegetmode (modep : Pointer) : Lib Int := do storeModes modep "__iso_modes"; return 0

/-- The directions of rounding become these ones (C23 7.6.5). -/
def setModes (rounding decimalRounding : Direction) : Lib Unit := do
  if rounding ≠ (← profile).floating.usual || decimalRounding ≠ .toNearest then checkAccess
  onThread (Machine.modifyThread fun thread => { thread with environment := { thread.environment with rounding, decimalRounding, isFound := false } })

/-- C23 7.6.6.5, 7.6.6.5p2/1, 7.6.6.5p2/3, 7.6.6.5p2/4, F.3p1/95 -/
def fesetmode (modep : Pointer) : Lib Int := do
  let (rounding, decimalRounding) ← if isDefault modep then pure ((← profile).floating.usual, .toNearest) else loadModes modep "__iso_modes" "7.6.6.5"
  setModes rounding decimalRounding
  return 0

/-- C23 7.6.7.2, 7.6.7.2p2, 7.6.7.2p3/1, 7.6.7.2p3/2 -/
def fegetenv (envp : Pointer) : Lib Int := do
  storeMember envp "__iso_environment" "__iso_flags" (.integer (← currentFlags))
  storeModes envp "__iso_environment"
  return 0

/-- C23 7.6.7.3, 7.6.7.3p2, 7.6.7.3p3 -/
def feholdexcept (envp : Pointer) : Lib Int := do
  let _ ← fegetenv envp
  setFlags 61 0
  return 0

/-- C23 7.6.7.4, 7.6.7.4p2/1, 7.6.7.4p3/1, 7.6.7.4p3/2 -/
def setEnvironment (place : String) (envp : Pointer) : Lib Int := do
  if isDefault envp then
    setModes (← profile).floating.usual .toNearest
    setFlags 61 0
  else
    let flags ← ofOurs envp "__iso_environment" "__iso_flags" place
    let (rounding, decimalRounding) ← loadModes envp "__iso_environment" place
    if flags < 0 || Nat.land flags.toNat 61 ≠ flags.toNat then undefined place 2
    setModes rounding decimalRounding
    setFlags 61 flags.toNat
  return 0

/-- C23 7.6.7.4 -/
def fesetenv (envp : Pointer) : Lib Int := setEnvironment "7.6.7.4" envp

/-- C23 7.6.7.5, 7.6.7.5p2/1, 7.6.7.5p3/1, 7.6.7.5p3/2 -/
def feupdateenv (envp : Pointer) : Lib Int := do
  let raised ← currentFlags
  let _ ← setEnvironment "7.6.7.5" envp
  setFlags raised raised
  return 0

/-- FLT_ROUNDS (C23 5.3.5.3.3p23/2, 5.3.5.3.3p23/4 to 5.3.5.3.3p23/8): 1 to the nearest, 0 toward zero, 2 upward, 3 downward. -/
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
    ++ forTypes "roundeven" (integral (some .toNearest) false) ++ forTypes "nearbyint" (integral none false) ++ forTypes "rint" (integral none true) ++ forTypes "lrint" (toWhole none true .long ⟨"7.12.10.5", 2⟩)
    ++ forTypes "llrint" (toWhole none true .longLong ⟨"7.12.10.5", 2⟩) ++ forTypes "lround" (toWhole (some .toNearestFromZero) false .long ⟨"7.12.10.7", 2⟩) ++ forTypes "llround" (toWhole (some .toNearestFromZero) false .longLong ⟨"7.12.10.7", 2⟩)
    ++ forTypes "fromfp" (fromfp true false) ++ forTypes "ufromfp" (fromfp false false) ++ forTypes "fromfpx" (fromfp true true) ++ forTypes "ufromfpx" (fromfp false true) ++ forTypes "fmod" (remainderOf false)
    ++ forTypes "remainder" (remainderOf true) ++ forTypes "remquo" remquo ++ forTypes "nan" nan ++ forTypes "nextafter" (fun type => nextafter type type) ++ forTypes "nexttoward" (fun type => nextafter type (widestBeside type))
    ++ forTypes "nextup" (nextTo true) ++ forTypes "nextdown" (nextTo false) ++ forTypes "canonicalize" canonicalize ++ forTypes "fdim" fdim ++ forTypes "fmax" (fun type (x y : Number) => extremeOf true false true type x y (isOld := true)) ++ forTypes "fmin" (fun type (x y : Number) => extremeOf false false true type x y (isOld := true))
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
    ++ [entry "feclearexcept" feclearexcept, entry "fegetexceptflag" fegetexceptflag, entry "feraiseexcept" feraiseexcept, entry "fesetexcept" fesetexcept, entry "fesetexceptflag" fesetexceptflag,
      entry "fetestexceptflag" fetestexceptflag, entry "fetestexcept" fetestexcept, entry "fegetmode" fegetmode, entry "fegetround" fegetround, entry "fe_dec_getround" fe_dec_getround, entry "fesetmode" fesetmode,
      entry "fesetround" (setRound false), entry "fe_dec_setround" (setRound true), entry "fegetenv" fegetenv, entry "feholdexcept" feholdexcept, entry "fesetenv" fesetenv, entry "feupdateenv" feupdateenv, entry "__iso_rounds" rounds]

end IsoC.Library.Math
