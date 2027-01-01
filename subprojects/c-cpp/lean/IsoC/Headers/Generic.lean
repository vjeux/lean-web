import IsoC.Gen.Headers
import IsoC.Types

/-!
# The names of <tgmath.h>

C23 7.27: which functions have a type-generic macro, and which of their parameters decide about the type. All of it follows from the declarations of the functions.
-/

namespace IsoC.Headers

/-- What the functions for a type have behind their names (C23 7.12.1p11, 7.3.1p4, H.11.3p1). -/
def suffixOf : FloatingType → String
  | .decimal32 => "d32"
  | .decimal64 => "d64"
  | .decimal128 => "d128"
  | own => own.suffix.toLower

/-- What the functions do that round to a narrower type (C23 7.12.15.1p1). -/
def narrowingOperations : List String := ["add", "sub", "mul", "div", "fma", "sqrt"]

/-- The prefixes of their macros: the two of the standard types, and one for each type of an interchange or extended format that has fewer digits than another one, by its type (C23 7.27p11, H.13p5/2 to H.13p5/5). -/
def narrowingFronts (further : List FloatingType) : List (String × FloatingType) :=
  [("f", .float), ("d", .double), ("d32", .decimal32), ("d64", .decimal64)] ++ further.map fun type => (suffixOf type, type)

/-- The names of all macros for them. -/
def narrowingNames (further : List FloatingType) : List (String × FloatingType) := (narrowingFronts further).flatMap fun (front, type) => narrowingOperations.map fun own => (front ++ own, type)

/-- Those with a partner for complex numbers whose name has a `c` in front (C23 7.27p8). -/
def withComplex : List String := ["acos", "asin", "atan", "acosh", "asinh", "atanh", "cos", "sin", "tan", "cosh", "sinh", "tanh", "exp", "log", "pow", "sqrt", "fabs"]
/-- Those for complex numbers alone (C23 7.27p10). -/
def onlyComplex : List String := ["carg", "cimag", "conj", "cproj", "creal"]
/-- Those for decimal numbers alone (C23 7.27p12). -/
def onlyDecimal : List String := ["quantize", "samequantum", "quantum", "llquantexp"]

/-- All macros of <tgmath.h> but for those that round to a narrower type (C23 7.27p8 to 7.27p12): each function of <math.h> for `double` with a parameter of that type, but for `modf` and `canonicalize`, and the others. -/
def typeGeneric : List String :=
  let isDouble : Spelled → Bool := fun own => match own with | .name "double" => true | _ => false
  let real := prototypes.filterMap fun own => match own.type with
    | .function _ parameters _ => if own.header = "math.h" && own.place.clause.startsWith "7.12" && parameters.any isDouble && own.name ≠ "modf" && own.name ≠ "canonicalize" && !(narrowingNames []).any fun (name, _) => own.name.startsWith name then some own.name else none
    | _ => none
  real.eraseDups ++ onlyComplex ++ onlyDecimal

/-- Which parameters of a function decide, by its declaration (C23 7.27p4, 7.27p5). -/
def decides (name : String) : List Bool :=
  let own := if onlyDecimal.contains name then name ++ "d64" else name
  match prototypes.find? fun other => other.name = own with
  | some { type := .function _ parameters _, .. } => parameters.map fun own => match own with | .name words => ["double", "double complex", "_Decimal64"].contains words | _ => false
  | _ => []

end IsoC.Headers
