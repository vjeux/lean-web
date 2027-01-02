import IsoC.Further
import IsoC.Gen.Headers
import IsoC.Types

/-!
# The names of <tgmath.h>

C23 7.27: which functions have a type-generic macro, and which of their parameters decide about the type. All of it follows from the declarations of the functions.
-/

namespace IsoC.Headers

/-- What a macro of <tgmath.h> does with an imaginary argument: the real function of its part, and whether the result is that much of the imaginary unit (C23 G.7p2). -/
def ofImaginary : List (String × String × Bool) :=
  [("cos", "cosh", false), ("sin", "sinh", true), ("tan", "tanh", true), ("cosh", "cos", false), ("sinh", "sin", true), ("tanh", "tan", true), ("asin", "asinh", true), ("atan", "atanh", true), ("asinh", "asin", true),
    ("atanh", "atan", true), ("fabs", "fabs", false)]

/-- What the functions for a type have behind their names (C23 7.12.1p11, 7.3.1p4, H.11.3p1, 7.12.1p1/2). -/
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

/-- The names of all macros for them (C23 7.27p11/1 to 7.27p11/5). -/
def narrowingNames (further : List FloatingType) : List (String × FloatingType) := (narrowingFronts further).flatMap fun (front, type) => narrowingOperations.map fun own => (front ++ own, type)

/-- Those with a partner for complex numbers whose name has a `c` in front (C23 7.27p8/2 to 7.27p8/20). -/
def withComplex : List String := ["acos", "asin", "atan", "acosh", "asinh", "atanh", "cos", "sin", "tan", "cosh", "sinh", "tanh", "exp", "log", "pow", "sqrt", "fabs"]
/-- Those for complex numbers alone (C23 7.27p10/1 to 7.27p10/3). -/
def onlyComplex : List String := ["carg", "cimag", "conj", "cproj", "creal"]
/-- Those for decimal numbers alone (C23 7.27p12/1 to 7.27p12/6). -/
def onlyDecimal : List String := ["quantize", "samequantum", "quantum", "llquantexp"]

/-- All macros of <tgmath.h> but for those that round to a narrower type (C23 7.27p8 to 7.27p12): each function of <math.h> for `double` with a parameter of that type, but for `modf` and `canonicalize`, and the others (C23 7.27p4/2,
7.27p5/3, 7.27p8/1, 7.27p9/1 to 7.27p9/3). -/
def typeGeneric : List String :=
  let isDouble : Spelled → Bool := fun own => match own with | .name "double" => true | _ => false
  let real := prototypes.filterMap fun own => match own.type with
    | .function _ parameters _ => if own.header = "math.h" && own.place.clause.startsWith "7.12" && parameters.any isDouble && own.name ≠ "modf" && own.name ≠ "canonicalize" && !(narrowingNames []).any fun (name, _) => own.name.startsWith name then some own.name else none
    | _ => none
  real.eraseDups ++ onlyComplex ++ onlyDecimal

/-- Which parameters of a function decide, by its declaration (C23 7.27p4/1, 7.27p4/3, 7.27p5/1, 7.27p5/2, 7.27p5/4). -/
def decides (name : String) : List Bool :=
  let own := if onlyDecimal.contains name then name ++ "d64" else name
  match prototypes.find? fun other => other.name = own with
  | some { type := .function _ parameters _, .. } => parameters.map fun own => match own with | .name words => ["double", "double complex", "_Decimal64"].contains words | _ => false
  | _ => []

/-- The functions of Table 7.1, in the order of their first letters, each by the name that it has for `double`: for them a constant direction of rounding holds where a program calls them by their names, for all standard and all binary types (C23 7.6.3p4/5 to 7.6.3p4/24,
H.10p4). -/
def roundedByPragma : List String :=
  ["acos", "asin", "atan", "acosh", "asinh", "atan2", "atanh", "acospi", "asinpi", "atanpi", "atan2pi"]
    ++ ["cos", "cbrt", "cosh", "cospi", "compoundn"]
    ++ ["erf", "exp", "erfc", "exp2", "exp10", "expm1", "exp2m1", "exp10m1"]
    ++ ["fma", "fdim"]
    ++ ["hypot"]
    ++ ["log", "log2", "ldexp", "log10", "log1p", "logp1", "lrint", "lgamma", "llrint", "log2p1", "log10p1"]
    ++ ["nearbyint"]
    ++ ["pow", "pown", "powr"]
    ++ ["rint", "rootn", "rsqrt"]
    ++ ["sin", "sinh", "sqrt", "sinpi", "scalbn", "scalbln"]
    ++ ["tan", "tanh", "tanpi", "tgamma"]

/-- The functions of both tables that convert characters, for which each of the two pragmas counts by the types of what is converted (C23 7.6.3p4/19 to 7.6.3p4/22, 7.6.4p2/21 to 7.6.4p2/24). -/
def convertingByPragma : List String :=
  ["atof", "printf", "fprintf", "sprintf", "snprintf", "vprintf", "vfprintf", "vsprintf", "vsnprintf", "scanf", "fscanf", "sscanf", "vscanf", "vfscanf", "vsscanf", "wprintf", "fwprintf", "swprintf", "vwprintf", "vfwprintf", "vswprintf",
    "wscanf", "fwscanf", "swscanf", "vwscanf", "vfwscanf", "vswscanf"]
    ++ ["printf", "fprintf", "sprintf", "snprintf", "vprintf", "vfprintf", "vsprintf", "vsnprintf", "scanf", "fscanf", "sscanf", "vscanf", "vfscanf", "vsscanf", "wprintf", "fwprintf", "swprintf", "snwprintf", "vwprintf", "vfwprintf", "vswprintf",
      "vsnwprintf", "wscanf", "fwscanf", "swscanf", "vwscanf", "vfwscanf", "vswscanf"].map (· ++ "_s")

/-- Whether what stands behind the name of a family is for a decimal type; none where no type has it (C23 7.6.3p4/23, 7.6.4p2/25, H.10p4/2, H.10p5/1). -/
def isDecimalSuffix? (suffix : String) : Option Bool := if ["", "f", "l"].contains suffix then some false else (furtherSuffix? suffix).map (·.isDecimal)

/-- What stands behind a name that begins so. -/
def behind? (front name : String) : Option String := if name.startsWith front then some (name.drop front.length).toString else none

/-- The functions that convert one encoding to another one, or from and to characters, as far as the tables are for them: `fMencfN` and the two for strings, and the same with the two encodings of decimal numbers (C23 H.10p4/3,
H.10p5/2). Those for wide strings are not among them. -/
def isOfEncodings (name : String) : Bool :=
  let isWidth (text : String) : Bool := text ≠ "" && text.all Char.isDigit
  let isOf (front : String) (kinds : List String) : Bool := kinds.any fun kind => match name.splitOn kind with
    | [before, width] => isWidth width && (["strfrom", "strto"].contains before || ((behind? front before).any isWidth))
    | _ => false
  isOf "f" ["encf"] || isOf "d" ["encbind", "encdecd"]

/-- Whether a name is one of those that round to a narrower type: that type stands in front of the operation and the one of the operands behind it, both with the same base (C23 7.6.3p4/18, 7.6.4p2/3, H.10p4/2, H.10p5/1). -/
def isNarrowing (name : String) : Bool :=
  narrowingOperations.any fun own => match name.splitOn own with
    | [front, behind] =>
      (front = "f" && ["", "l"].contains behind) || (front = "d" && behind = "l") || (front = "d" && behind = "")
        || (match furtherSuffix? front, furtherSuffix? behind with | some a, some b => a.isDecimal = b.isDecimal | _, _ => false)
    | _ => false

/-- Whether a constant direction of rounding counts for a function that is called by this name: for those of Table 7.1 with a standard or a binary type, and for those of Table 7.2 with a decimal one (C23 7.6.3p4/2, 7.6.3p4/3, 7.6.4p2/3,
H.10p3/1, H.10p3/2, H.10p4/1, H.10p5/1). Which one of the two pragmas that is, its type says. -/
def isRoundedByPragma (name : String) : Bool :=
  let isOf (families : List String) (holds : String → Bool) : Bool := families.any fun family => (behind? family name).any holds
  isOf roundedByPragma (fun suffix => (isDecimalSuffix? suffix).isSome) || isOf ["quantize"] (fun suffix => isDecimalSuffix? suffix = some true) || isNarrowing name || convertingByPragma.contains name
    || isOf ["strfrom"] (fun suffix => suffix = "d" || (suffix ≠ "" && (isDecimalSuffix? suffix).isSome))
    || isOf ["strto", "wcsto"] (fun suffix => ["d", "f", "ld"].contains suffix || (furtherSuffix? suffix).isSome) || isOfEncodings name

end IsoC.Headers
