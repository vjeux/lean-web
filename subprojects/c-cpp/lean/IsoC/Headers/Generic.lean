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

/-- The functions of both tables that convert characters, for which each of the two pragmas counts by the types of what is converted (C23 7.6.3p4/19 to 7.6.3p4/22, 7.6.4p2/20 to 7.6.4p2/23). -/
def convertingByPragma : List String :=
  ["atof", "printf", "fprintf", "sprintf", "snprintf", "vprintf", "vfprintf", "vsprintf", "vsnprintf", "scanf", "fscanf", "sscanf", "vscanf", "vfscanf", "vsscanf", "wprintf", "fwprintf", "swprintf", "vwprintf", "vfwprintf", "vswprintf",
    "wscanf", "fwscanf", "swscanf", "vwscanf", "vfwscanf", "vswscanf"]
    ++ ["printf", "fprintf", "sprintf", "snprintf", "vprintf", "vfprintf", "vsprintf", "vsnprintf", "scanf", "fscanf", "sscanf", "vscanf", "vfscanf", "vsscanf", "wprintf", "fwprintf", "swprintf", "snwprintf", "vwprintf", "vfwprintf", "vswprintf",
      "vsnwprintf", "wscanf", "fwscanf", "swscanf", "vwscanf", "vfwscanf", "vswscanf"].map (· ++ "_s")

/-- For which kind of types the function of a family is that has this behind the name of the family: for standard and binary ones, or for decimal ones (C23 7.6.3p4/23, 7.6.3p4/24, 7.6.4p2/24, 7.6.4p2/25, H.10p4/2, H.10p5/1). -/
def isDecimalBehind? (suffix : String) : Option Bool :=
  if ["", "f", "l"].contains suffix then some false
  else if suffix.startsWith "f" || suffix.startsWith "d" then (furtherSuffix? suffix).map (·.isDecimal)
  else none

/-- Whether a name is that of such a function of one of some families. -/
def isOfFamily (families : List String) (holds : Bool → Bool) (name : String) : Bool :=
  families.any fun front => name.startsWith front && (isDecimalBehind? (name.drop front.length).toString).any holds

/-- The functions of Annex H that go by encodings and are affected, too: between two formats, from characters and to characters. Those for wide characters aren't among them (C23 H.10p4/3, H.10p5/2). -/
def isOfEncodings (name : String) : Bool :=
  let isFormat (text : String) : Bool := ["f", "bind", "decd"].any fun front => text.startsWith front && (text.drop front.length).toString.toNat?.isSome
  match name.splitOn "enc" with
  | [front, format] => isFormat format && (front = "strfrom" || front = "strto" || ((front.startsWith "f" || front.startsWith "d") && (front.drop 1).toString.toNat?.isSome))
  | _ => false

/-- Whether a pragma for a constant direction counts for a call of a function by this name (C23 7.6.3p4/2, 7.6.3p4/3): those of Tables 7.1 and 7.2, which Annex H widens to all binary and all decimal types (C23 H.10p3/1, H.10p3/2, H.10p4/1,
H.10p5/1). The second table has `quantize` beside the same families, and no function with a narrower result (C23 7.6.4p2/3, 7.6.4p2/6 to 7.6.4p2/23, 7.27p13). -/
def isRoundedByPragma (name : String) : Bool :=
  -- C23 7.6.3p4/18: `fadd`, `daddl`, and by H.10p4/2 `f32addf64` and `f32xaddf64x`.
  let isNarrowing := narrowingOperations.any fun operation => match name.splitOn operation with
    | [front, behind] => (front = "d" && ["", "l"].contains behind) || ((isDecimalBehind? front).any (!·) && !["", "l"].contains front && (isDecimalBehind? behind).any (!·) && behind ≠ "f")
    | _ => false
  let isOfText := ["strfrom", "strto", "wcsto"].any fun front => match (name.drop front.length).toString with
    | "d" | "f" | "ld" => name.startsWith front
    | "l" => name = "strfroml"
    | behind => name.startsWith front && (behind.startsWith "f" || behind.startsWith "d") && (furtherSuffix? behind).isSome
  convertingByPragma.contains name || isOfText || isNarrowing || isOfEncodings name || isOfFamily roundedByPragma (fun _ => true) name || isOfFamily ["quantize"] id name

end IsoC.Headers
