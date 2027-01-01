import IsoC.Floating.Complex
import IsoC.Library.Math

/-!
# <complex.h>

C23 7.3, with what Annex G asks of it (C23 G.6).
-/

namespace IsoC.Library.ComplexNumbers

open Floating (Number Answer)
open Floating Math

abbrev Complex := Number × Number

/-- The suffixes of the functions, and the type of the parts (C23 7.3.1p4, H.9p2/2). -/
def suffixes : List (String × FloatingType) := Math.suffixes.filter fun (_, type) => !type.isDecimal

def forTypes {α : Type} [Callable α] (name : String) (own : FloatingType → α) : List Entry := suffixes.map fun (suffix, type) => entry (name ++ suffix) (own type)

/-- Both parts of a result. Whether an exception comes that Annex G leaves open is asked where the program may look at it. -/
def given (type : FloatingType) (own : Elementary.Pair) : Lib Complex := do
  let isOpen := own.mayBeInvalid && (← read).pragmas.accesses
  if isOpen && (← ask "G.6.1" 9 2) = 1 then raise { invalid := true }
  return (← Math.given type own.re, ← Math.given type own.im)

/-- A function of one number. A sign that is left open is asked for where it says something (C23 G.6.2.1p1/10). -/
def unary (f : Elementary.Place → Bool → Number → Number → Elementary.Pair) (type : FloatingType) (z : Complex) : Lib Complex := do
  let place ← placeOf type
  let (plus, minus) := (f place false z.1 z.2, f place true z.1 z.2)
  let isMinus ← if plus = minus then pure 0 else ask "G.6.1" 9 2
  given type (if isMinus = 1 then minus else plus)

/-- C23 7.3.5.2, 7.3.5.3, 7.3.5.5 and 7.3.5.6 by the hyperbolic ones: −i·f(iz) (C23 G.6.1p8). -/
def turned (f : Elementary.Place → Bool → Number → Number → Elementary.Pair) (place : Elementary.Place) (isMinus : Bool) (x y : Number) : Elementary.Pair := (f place isMinus y x).swap

/-- C23 7.3.5.4: cosh(iz). -/
def ccos (place : Elementary.Place) (isMinus : Bool) (x y : Number) : Elementary.Pair := Elementary.ccosh place isMinus y.negate x

def unaries : List (String × (Elementary.Place → Bool → Number → Number → Elementary.Pair)) :=
  [("cacos", Elementary.cacos), ("casin", turned Elementary.casinh), ("catan", turned Elementary.catanh), ("ccos", ccos), ("csin", turned Elementary.csinh), ("ctan", turned Elementary.ctanh), ("cacosh", Elementary.cacosh),
    ("casinh", Elementary.casinh), ("catanh", Elementary.catanh), ("ccosh", Elementary.ccosh), ("csinh", Elementary.csinh), ("ctanh", Elementary.ctanh), ("cexp", Elementary.cexp), ("clog", fun place _ => Elementary.clog place),
    ("csqrt", Elementary.csqrt)]

/-- C23 7.3.8.1 and 7.3.9.1 (C23 G.6.1p7). -/
def cabs (type : FloatingType) (z : Complex) : Lib Number := do
  let place ← placeOf type
  Math.given type (Elementary.hypot place z.1 z.2)
def carg (type : FloatingType) (z : Complex) : Lib Number := do
  let place ← placeOf type
  Math.given type (Elementary.atan2 place false z.2 z.1)

/-- C23 7.3.9.2, 7.3.9.4 and 7.3.9.6 -/
def cimag (_type : FloatingType) (z : Complex) : Lib Number := return z.2
def conj (_type : FloatingType) (z : Complex) : Lib Complex := return (z.1, z.2.negate)
def creal (_type : FloatingType) (z : Complex) : Lib Number := return z.1

/-- C23 7.3.9.5 -/
def cproj (type : FloatingType) (z : Complex) : Lib Complex := do
  if z.1.isInfinite || z.2.isInfinite then return (.infinity false, .zero ((← profile).format type) z.2.isNegative) else return z

/-- C23 7.3.8.2, G.6.5.1: where the formula has no numbers, it is the formula all the same: e to the power y·ln x. -/
def cpow (type : FloatingType) (x y : Complex) : Lib Complex := do
  let place ← placeOf type
  let isFinite := x.1.isFinite && x.2.isFinite && y.1.isFinite && y.2.isFinite
  if y.1.isZero && y.2.isZero then return (Elementary.one place, .zero place.format)
  if isFinite && !(x.1.isZero && x.2.isZero) then return ← given type (Elementary.cpowFinite place x.1 x.2 y.1 y.2)
  let log := Elementary.clog place x.1 x.2
  let (profile, tags) := (← profile, (← types).tags)
  let (product, _) ← (binaryValue profile tags place.mode.direction .multiply (.complex type) (.complex y.1 y.2) (.complex log.re.value log.im.value) : Except Stop _)
  let .complex a b := product | unsupported "7.3.8.2" 2
  given type (Elementary.cexp place false a b)

def entries : List Entry :=
  (unaries.flatMap fun (name, f) => forTypes name (unary f)) ++ forTypes "cabs" cabs ++ forTypes "carg" carg ++ forTypes "cimag" cimag ++ forTypes "conj" conj ++ forTypes "creal" creal ++ forTypes "cproj" cproj
    ++ forTypes "cpow" cpow

end IsoC.Library.ComplexNumbers
