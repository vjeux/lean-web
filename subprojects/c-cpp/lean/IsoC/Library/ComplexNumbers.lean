import IsoC.Floating.Complex
import IsoC.Library.Math

/-!
# <complex.h>

C23 7.3, with what Annex G asks of it (C23 G.6).
-/

namespace IsoC.Library.ComplexNumbers

open Floating (Number Answer)
open Floating Math

/-- A complex number: its real and its imaginary part (C23 6.2.5p17). -/
abbrev Complex := Number × Number

/-- The suffixes of the functions, and the type of the parts (C23 7.3.1p4, H.9p2/2). -/
def suffixes : List (String × FloatingType) := Math.suffixes.filter fun (_, type) => !type.isDecimal

/-- A function for each type, by its suffix. -/
def forTypes {α : Type} [Callable α] (name : String) (own : FloatingType → α) : List Entry := suffixes.map fun (suffix, type) => entry (name ++ suffix) (own type)

/-- Both parts of a result. Whether an exception comes that Annex G leaves open is asked where the program may look at it (C23 7.3.2p1/2). -/
def given (type : FloatingType) (own : Elementary.Pair) : Lib Complex := do
  let isOpen := own.mayBeInvalid && (← read).pragmas.accesses
  if isOpen then
    if (← ask "G.6.1" 9 2) = 1 then raise { invalid := true }
  return (← Math.given type own.re, ← Math.given type own.im)

/-- A function of one number. A sign that is left open is asked for where it says something (C23 G.6.2.1p1/10, G.6.1p3/1, G.6.1p3/2, G.6.1p5/2). -/
def unary (own : Place) (f : Elementary.Place → Bool → Number → Number → Elementary.Pair) (type : FloatingType) (z : Complex) : Lib Complex := do
  let place ← placeOfOwn type
  let (plus, minus) := (f place false z.1 z.2, f place true z.1 z.2)
  let isMinus ← if plus = minus then pure 0 else ask own.clause own.paragraph 2
  let result := if isMinus = 1 then minus else plus
  let isOther ← if own.clause = "G.6.4.1" && Elementary.hasOpenSigns z.1 z.2 then ask own.clause own.paragraph 2 else pure 0
  -- What a NaN that signals does here is up to the implementation (C23 G.6.1p5/2): it is heard, where `heard` has left it as it is.
  if z.1.isSignaling || z.2.isSignaling then raise { invalid := true }
  given type (if isOther = 1 then result.conj else result)

/-- C23 7.3.5.2, 7.3.5.3, 7.3.5.5 and 7.3.5.6 by the hyperbolic ones: −i·f(iz) (C23 G.6.1p8/1, G.6.1p8/2, 7.3.5.2p2, 7.3.5.2p3, 7.3.5.3p2, 7.3.5.3p3, 7.3.5.5p2, 7.3.5.5p3, 7.3.5.6p2, 7.3.5.6p3). -/
def turned (f : Elementary.Place → Bool → Number → Number → Elementary.Pair) (place : Elementary.Place) (isMinus : Bool) (x y : Number) : Elementary.Pair := (f place isMinus y x).swap

/-- C23 7.3.5.4, 7.3.5.4p2, 7.3.5.4p3: cosh(iz). -/
def ccos (place : Elementary.Place) (isMinus : Bool) (x y : Number) : Elementary.Pair := Elementary.ccosh place isMinus y.negate x

def unaries : List (String × Place × (Elementary.Place → Bool → Number → Number → Elementary.Pair)) :=
  [("cacos", ⟨"G.6.2.1", 1⟩, Elementary.cacos), ("casin", ⟨"G.6.3.2", 1⟩, turned Elementary.casinh), ("catan", ⟨"G.6.3.3", 1⟩, turned Elementary.catanh), ("ccos", ⟨"G.6.3.4", 1⟩, ccos), ("csin", ⟨"G.6.3.5", 1⟩, turned Elementary.csinh), ("ctan", ⟨"G.6.3.6", 1⟩, turned Elementary.ctanh), ("cacosh", ⟨"G.6.3.1", 1⟩, Elementary.cacosh),
    ("casinh", ⟨"G.6.3.2", 1⟩, Elementary.casinh), ("catanh", ⟨"G.6.3.3", 1⟩, Elementary.catanh), ("ccosh", ⟨"G.6.3.4", 1⟩, Elementary.ccosh), ("csinh", ⟨"G.6.3.5", 1⟩, Elementary.csinh), ("ctanh", ⟨"G.6.3.6", 1⟩, Elementary.ctanh), ("cexp", ⟨"G.6.4.1", 1⟩, Elementary.cexp), ("clog", ⟨"G.6.4.2", 1⟩, fun place _ => Elementary.clog place),
    ("csqrt", ⟨"G.6.5.2", 1⟩, Elementary.csqrt)]

/-- C23 7.3.8.1 and 7.3.9.1 (C23 G.6.1p7/1, G.6.1p7/2, 7.3.8.1p2, 7.3.8.1p3). -/
def cabs (type : FloatingType) (z : Complex) : Lib Number := do
  let place ← placeOfOwn type
  Math.given type (Elementary.hypot place z.1 z.2)
/-- C23 7.3.9.1p2, 7.3.9.1p3 -/
def carg (type : FloatingType) (z : Complex) : Lib Number := do
  let place ← placeOfOwn type
  Math.given type (Elementary.atan2 place false z.2 z.1)

/-- C23 7.3.9.2, 7.3.9.4 and 7.3.9.6, 7.3.9.2p2, 7.3.9.2p3, G.6.1p6/1, G.6.1p6/2 -/
def cimag (_type : FloatingType) (z : Complex) : Lib Number := return z.2
/-- C23 7.3.9.4p2, 7.3.9.4p3 -/
def conj (_type : FloatingType) (z : Complex) : Lib Complex := return (z.1, z.2.negate)
/-- C23 7.3.9.6p2, 7.3.9.6p3 -/
def creal (_type : FloatingType) (z : Complex) : Lib Number := return z.1

/-- C23 7.3.9.5, 7.3.9.5p2/1 to 7.3.9.5p2/3, 7.3.9.5p3 -/
def cproj (type : FloatingType) (z : Complex) : Lib Complex := do
  if z.1.isInfinite || z.2.isInfinite then return (.infinity false, .zero ((← profile).format type) z.2.isNegative) else return z

/-- C23 7.3.8.2, G.6.5.1: where the formula has no numbers, it is the formula all the same: e to the power y·ln x (C23 7.3.8.2p2, 7.3.8.2p3, G.6.5.1p1). -/
def cpow (type : FloatingType) (x y : Complex) : Lib Complex := do
  let place ← placeOfOwn type
  -- C23 G.6.5.1p1
  let isOpen := (← read).pragmas.accesses
  if isOpen then raise (.ofBits (← ask "G.6.5.1" 1 32))
  let isFinite := x.1.isFinite && x.2.isFinite && y.1.isFinite && y.2.isFinite
  if y.1.isZero && y.2.isZero then return (Elementary.one place, .zero place.format)
  if isFinite && !(x.1.isZero && x.2.isZero) then return ← given type (Elementary.cpowFinite place x.1 x.2 y.1 y.2)
  let log := Elementary.clog place x.1 x.2
  let (profile, tags) := (← profile, (← types).tags)
  let (product, _) ← (binaryValue profile tags place.mode.direction .multiply (.complex type) (.complex y.1 y.2) (.complex log.re.value log.im.value) : Except Stop _)
  let .complex a b := product | unsupported "7.3.8.2" 2
  given type (Elementary.cexp place false a b)

/-- The functions of <complex.h> by their names (C23 7.3). -/
def entries : List Entry :=
  (unaries.flatMap fun (name, place, f) => forTypes name (unary place f)) ++ forTypes "cabs" cabs ++ forTypes "carg" carg ++ forTypes "cimag" cimag ++ forTypes "conj" conj ++ forTypes "creal" creal ++ forTypes "cproj" cproj
    ++ forTypes "cpow" cpow

end IsoC.Library.ComplexNumbers
