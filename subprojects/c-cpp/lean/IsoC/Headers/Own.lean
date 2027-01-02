import IsoC.Headers.Generic
import IsoC.Layout
import IsoC.Representation

/-!
# Our headers

C23 7.1.2: what `#include <…>` brings. The functions are those of the text, by their names and types, and the types and macros are written here, with the values that the profile has. Names that begin with `__iso_` are reserved for the
implementation (C23 7.1.3p1), and no program can have them.
-/

namespace IsoC.Headers

/-- The name of an integer type as a program writes it. -/
def spell : IntegerType → String
  | .bool => "bool"
  | .char => "char"
  | .standard isSigned of =>
    let word := match of with
      | .signedChar => "char"
      | .short => "short"
      | .int => "int"
      | .long => "long"
      | .longLong => "long long"
    if isSigned then (if of = .signedChar then "signed char" else word) else "unsigned " ++ word
  | .bitPrecise isSigned width => (if isSigned then "" else "unsigned ") ++ s!"_BitInt({width})"
  | .extended isSigned number => IntegerType.extendedName isSigned number

/-- An integer constant expression with a value, and with the type that an object of some type has after the integer promotions (C23 5.3.5.3.2p2/1, 5.3.5.3.2p2/2, 5.3.5.3.2p3/1, 5.3.5.3.2p3/2). The least value of a type is none of its
constants, but one more than it is, negated (C23 7.1.2p7, 7.1.4p1/10). -/
def constant (profile : Profile) (type : IntegerType) (n : Int) : String :=
  let type := type.promoted profile.integers
  let suffix := match type with
    | .standard isSigned .long => if isSigned then "L" else "UL"
    | .standard isSigned .longLong => if isSigned then "LL" else "ULL"
    | .standard false _ => "U"
    -- No suffix of the text says such a type. This one only our headers can write, since names with two underscores in front belong to the implementation.
    | .extended isSigned number => IntegerType.extendedSuffix isSigned number
    | _ => ""
  if n < 0 then s!"(-{-(n + 1)}{suffix} - 1)" else s!"{n}{suffix}"

/-- A floating constant with exactly this value: in hexadecimal for a binary type (C23 6.4.5.3p4/5), and with its digits and its exponent for a decimal one (C23 6.4.5.3p7). -/
def floating (profile : Profile) (type : FloatingType) (x : Floating.Number) : String :=
  let suffix := type.suffix
  match x with
  | .finite s c q =>
    let sign := if s then "-" else ""
    if (profile.format type).base = 10 then s!"{sign}{c}E{q}{suffix}" else s!"{sign}0x{String.ofList (Nat.toDigits 16 c)}p{q}{suffix}"
  | _ => "0"

/-- A line `#define`. -/
def define (name value : String) : String := s!"#define {name} {value}"

/-- The macro for the version of a header (C23 7.1.2p6/2, 7.1.2p6/3). -/
def version (name : String) : String := define s!"__STDC_VERSION_{name}_H__" "202311L"

/-- C23 7.1.2p1/4 -/
def typedef (name : String) (type : IntegerType) : String := s!"typedef {spell type} {name};"

/-- C23 7.21.1p4/3 -/
def null : String := define "NULL" "((void *)0)"

/-- The declarations of `size_t` and `wchar_t` (C23 7.21.1p3). -/
def size (profile : Profile) : String := typedef "size_t" profile.integers.sizes
def wide (profile : Profile) : String := typedef "wchar_t" profile.integers.wideCharacters

/-- C23 7.2.1, 7.2.1p1/1 to 7.2.1p1/6, 7.2.1p2/1, 7.2.1p4/1 to 7.2.1p4/3, 7.2.2.1p3 -/
def assertH : List String :=
  ["#undef assert", version "ASSERT", "#ifdef NDEBUG", define "assert(...)" "((void)0)", "#else", "void __iso_assert(const char *, const char *, int, const char *);",
    define "assert(...)" "(__iso_scalar((__VA_ARGS__)) ? (void)0 : __iso_assert(#__VA_ARGS__, __FILE__, __LINE__, __func__))", "#endif"]

/-- C23 7.5, 7.5p1, 7.5p2/1 to 7.5p2/4 -/
def errnoH (profile : Profile) : List String :=
  (profile.library.errors.map fun (name, number, _) => define name (toString number)) ++ ["extern thread_local int __iso_errno;", define "errno" "__iso_errno"]

/-- C23 7.10, 5.3.5.3.2: the limits are those of the profile (C23 5.3.5.3.1p1, 5.3.5.3.2p1/1, 5.3.5.3.2p1/3 to 5.3.5.3.2p1/25, 5.3.5.3.2p4/1, 5.3.5.3.2p4/2, 7.10p1, 7.10p2/1 to 7.10p2/3, 7.10p3/1). -/
def limitsH (profile : Profile) : List String :=
  let own := profile.integers
  let signed (name : String) (type : IntegerType) : List String :=
    [define (name ++ "_WIDTH") (toString (own.width type)), define (name ++ "_MAX") (constant profile type (own.greatestOf type)), define (name ++ "_MIN") (constant profile type (own.least type))]
  let unsigned (name : String) (type : IntegerType) : List String :=
    [define (name ++ "_WIDTH") (toString (own.width type)), define (name ++ "_MAX") (constant profile type (own.greatestOf type))]
  [version "LIMITS", define "BOOL_WIDTH" "1", define "BOOL_MAX" "1", define "CHAR_BIT" (toString own.byteBits), define "MB_LEN_MAX" (toString profile.characters.longest), define "BITINT_MAXWIDTH" (toString own.mostBits)]
    ++ signed "CHAR" .char ++ signed "SCHAR" .signedChar ++ unsigned "UCHAR" .unsignedChar ++ signed "SHRT" .short ++ unsigned "USHRT" .unsignedShort ++ signed "INT" .int ++ unsigned "UINT" .unsignedInt
    ++ signed "LONG" .long ++ unsigned "ULONG" .unsignedLong ++ signed "LLONG" .longLong ++ unsigned "ULLONG" .unsignedLongLong

/-- How often a base can be taken out of a number that isn't less than 1: the integral part of its logarithm. -/
def logarithm (base : Nat) (numerator denominator : Nat) : Int :=
  let rec up (fuel : Nat) (power : Nat) (found : Nat) : Nat :=
    match fuel with
    | 0 => found
    | fuel + 1 => if power * base * denominator ≤ numerator then up fuel (power * base) (found + 1) else found
  up 20000 1 0

/-- The characteristics of a type (C23 5.3.5.3.3p31 to 5.3.5.3.3p33, 5.3.5.3.3p21/1, 5.3.5.3.3p21/3, 5.3.5.3.3p27/1 to 5.3.5.3.3p27/4, 5.3.5.3.3p31/4 to 5.3.5.3.3p31/6, 5.3.5.3.3p31/8, 5.3.5.3.3p31/13, 5.3.5.3.3p31/15 to 5.3.5.3.3p31/17,
5.3.5.3.3p31/19 to 5.3.5.3.3p31/21, 5.3.5.3.3p31/23, 5.3.5.3.3p32/2 to 5.3.5.3.3p32/4, 5.3.5.3.3p32/6, 5.3.5.3.3p33/2 to 5.3.5.3.3p33/8, 5.3.5.3.4p6/7 to 5.3.5.3.4p6/19, H.3p4/1, H.3p4/2, H.3p4/5, H.3p7/1 to H.3p7/31): with `p` digits in
the base `b`, and exponents from `least` to `greatest`. -/
def characteristics (profile : Profile) (front : String) (type : FloatingType) : List String :=
  let format := profile.format type
  let (b, p) := (format.base, format.precision)
  let value (c : Nat) (q : Int) : String := floating profile type (.finite false c q)
  -- C23 5.3.5.3.3p31/7, 5.3.5.3.3p31/14: 1 + p log10 b upwards, and (p - 1) log10 b downwards.
  let digits := if b = 10 then p else (logarithm 10 (b ^ p) 1).toNat + 2
  let kept := if b = 10 then p else (logarithm 10 (b ^ (p - 1)) 1).toNat
  let greatest := b ^ p - 1
  -- C23 5.3.5.3.3p31/18, 5.3.5.3.3p31/22
  let least10 : Int := if b = 10 then format.least - 1 else -(logarithm 10 (b ^ (1 - format.least).toNat) 1)
  let greatest10 : Int := if b = 10 then format.greatest - 1 else logarithm 10 (greatest * b ^ (format.greatest - p).toNat) 1
  [define (front ++ "_MANT_DIG") (toString p), define (front ++ "_MIN_EXP") s!"({format.least})", define (front ++ "_MAX_EXP") (toString format.greatest), define (front ++ "_MAX") (value greatest format.greatestQuantum),
    define (front ++ "_EPSILON") (value 1 (1 - p)), define (front ++ "_MIN") (value (b ^ (p - 1)) format.leastQuantum), define (front ++ "_TRUE_MIN") (value 1 format.leastQuantum)]
    ++ (if b = 10 then [] else
      [define (front ++ "_DECIMAL_DIG") (toString digits), define (front ++ "_DIG") (toString kept), define (front ++ "_MAX_10_EXP") (toString greatest10),
        define (front ++ "_MIN_10_EXP") s!"({least10})"]) ++ (if b = 10 || !type.isStandard then [] else
      -- Annex H has none of these for its types (C23 H.3p7).
      [define (front ++ "_NORM_MAX") (value greatest format.greatestQuantum), define (front ++ "_HAS_SUBNORM") (if format.hasSubnormals then "1" else "0"),
        define (front ++ "_IS_IEC_60559") (if format.isOfIec60559 then "1" else "0")])

/-- A NaN and an infinity of a type as a constant expression: the operators of ours give them, and nothing else can (C23 5.3.5.3.3p30/2 to 5.3.5.3.3p30/4, 5.3.5.3.4p5/2, 5.3.5.3.4p5/3). -/
def nanOf (suffix : String) : String := s!"(__iso_nan(0.0{suffix}))"
/-- C23 5.3.5.3.3p28/2 to 5.3.5.3.3p28/4, 5.3.5.3.4p3/2, 5.3.5.3.4p3/3 -/
def signalingOf (suffix : String) : String := s!"(__iso_snan(0.0{suffix}))"
/-- C23 5.3.5.3.3p29/2 to 5.3.5.3.3p29/4, 5.3.5.3.4p4/2, 5.3.5.3.4p4/3 -/
def infinityOf (suffix : String) : String := s!"(__iso_infinity(0.0{suffix}))"

/-- The name of a type of Annex H in the macros for it: `FLT32X`, `DEC96` (C23 H.3p4/3, H.3p4/4). -/
def frontOf : FloatingType → String
  | .interchange width => s!"FLT{width}"
  | .extended width => s!"FLT{width}X"
  | .decimalInterchange width => s!"DEC{width}"
  | .decimalExtended width => s!"DEC{width}X"
  | _ => ""

/-- What only a program gets that asks for Annex H before it includes the header (C23 H.8p1, H.11.4.2.2p1/1, H.11.4.2.3p1/1, H.11.4.3.2p1/1, H.11.4.3.3p1/1, H.12.4.2p1/1, H.12.4.3p1/1, H.12.5.2p1/1, H.12.5.3p1/1, H.12.5.4p1/1,
H.12.5.5p1/1). -/
def whenWanted (lines : List String) : List String := if lines.isEmpty then [] else "#ifdef __STDC_WANT_IEC_60559_TYPES_EXT__" :: lines ++ ["#endif"]

/-- What only a program gets that asks for the functions of Annex F that bind to operations of ISO/IEC 60559, and for what goes with decimal types (C23 7.12.1p4/4, 7.12.1p6/1, F.5p1/3, F.10.13.2p1/1, F.10.13.3p1/1, F.10.14.2p1/1,
F.10.14.3p1/1, F.10.14.4p1/1). -/
def whenAsked (lines : List String) : List String := if lines.isEmpty then [] else "#ifdef __STDC_WANT_IEC_60559_EXT__" :: lines ++ ["#endif"]

/-- The characteristics of the types of Annex H, and how many digits keep a number of a format that no type has (C23 H.3p5/2, H.3p5/3, H.3p7, H.3p6/1 to H.3p6/3). -/
def furtherCharacteristics (profile : Profile) : List String :=
  (profile.floating.further.flatMap fun type => define (frontOf type ++ "_SNAN") (signalingOf type.suffix) :: characteristics profile (frontOf type) type)
    ++ profile.floating.encodings.flatMap fun width => (characteristics profile s!"FLT{width}" (.interchange width)).filter fun line => (line.splitOn "_DIG ").length = 2 && (line.splitOn "MANT").length = 1

/-- C23 7.7, 5.3.5.3.3, 5.3.5.3.4, 5.3.5.3.1p1/1, 5.3.5.3.3p21/2, 5.3.5.3.3p31/2, 5.3.5.3.3p31/3, 5.3.5.3.3p31/9 to 5.3.5.3.3p31/11, 5.3.5.3.4p1/2, 5.3.5.3.4p1/3, 7.7p1, 7.7p2/1 to 7.7p2/3, 7.7p3/1, F.2.2p2/1, F.2.2p2/2, F.3p1/83, F.5p1/1
to F.5p1/6 -/
def floatH (profile : Profile) : List String :=
  let own := profile.floating
  let widest := [own.float, own.double, own.longDouble].foldl (fun most format => max most format.precision) 0
  [version "FLOAT", define "FLT_ROUNDS" "__iso_rounds()", "int __iso_rounds(void);", define "FLT_EVAL_METHOD" (toString own.evaluation), define "FLT_RADIX" (toString own.float.base),
    define "DECIMAL_DIG" (toString ((logarithm 10 (own.float.base ^ widest) 1).toNat + 2)), define "INFINITY" (infinityOf "F"), define "NAN" (nanOf "F"), define "FLT_SNAN" (signalingOf "F"),
    define "DBL_SNAN" (signalingOf ""), define "LDBL_SNAN" (signalingOf "L"),
    -- C23 F.5p1: every number of digits is rounded correctly here.
    "#ifdef __STDC_WANT_IEC_60559_EXT__", define "CR_DECIMAL_DIG" (constant profile profile.integers.greatest.toUnsigned (profile.integers.greatestOf profile.integers.greatest.toUnsigned)), "#endif"]
    ++ characteristics profile "FLT" .float ++ characteristics profile "DBL" .double ++ characteristics profile "LDBL" .longDouble
    ++ (if own.hasDecimal then
      [define "DEC_EVAL_METHOD" (toString own.decimalEvaluation), define "DEC_INFINITY" (infinityOf "DF"), define "DEC_NAN" (nanOf "DF"), define "DEC32_SNAN" (signalingOf "DF"), define "DEC64_SNAN" (signalingOf "DD"),
        define "DEC128_SNAN" (signalingOf "DL")]
        ++ characteristics profile "DEC32" .decimal32 ++ characteristics profile "DEC64" .decimal64 ++ characteristics profile "DEC128" .decimal128
      else [])

/-- C23 7.9, 7.9p1/1, 7.9p1/2 -/
def iso646H : List String :=
  [("and", "&&"), ("or", "||"), ("not", "!"), ("bitand", "&"), ("bitor", "|"), ("xor", "^"), ("compl", "~"), ("and_eq", "&="), ("or_eq", "|="), ("xor_eq", "^="), ("not_eq", "!=")].map fun (name, value) => define name value

/-- C23 7.21, 7.21.3p1/1, 7.21.3p1/2, 7.21.1p1/1, 7.21.1p1/2, 7.21.1p2/1 to 7.21.1p2/3, 7.21.1p3/1 to 7.21.1p3/12, 7.21.1p4/1, 7.21.1p4/2, 7.21.1p4/4, 7.21.1p4/6 -/
def stddefH (profile : Profile) : List String :=
  [version "STDDEF", null, size profile, wide profile, typedef "ptrdiff_t" profile.integers.differences, "typedef typeof_unqual(nullptr) nullptr_t;",
    s!"typedef struct __iso_max_align \{ alignas({profile.storage.greatestAlignment}) long long __iso_a; long double __iso_b; } max_align_t;", define "unreachable()" "(__iso_unreachable())",
    define "offsetof(type, member)" "(__iso_offsetof(((type *)0)->member))"]

/-- The integer types of an implementation that aren't bit-precise: the standard ones, and then the extended ones (C23 6.2.5p4, 6.2.5p8). -/
def typesWithNames (profile : Profile) (isSigned : Bool) : List IntegerType :=
  [Standard.signedChar, .short, .int, .long, .longLong].map (IntegerType.standard isSigned) ++ (List.range profile.integers.extended.length).map (IntegerType.extended isSigned)

/-- The type with a width, the first one of them (C23 7.22.2.2p3, 7.22.1p4/4, 7.22.2.2p1/1, 7.22.2.2p1/2, 7.22.2.2p2/1, 7.22.2.2p2/2). -/
def ofWidth (profile : Profile) (isSigned : Bool) (width : Nat) : Option IntegerType :=
  (typesWithNames profile isSigned).find? fun type => profile.integers.width type = width

/-- The smallest type with at least so many bits, and the one that has just these where there is one (C23 7.22.2.3p1/1, 7.22.2.3p2/1, 7.22.2.3p3/1, 7.22.2.3p3/2, 7.22.2.3p1/2, 7.22.2.3p2/2). -/
def leastOfWidth (profile : Profile) (isSigned : Bool) (width : Nat) : Option IntegerType :=
  (ofWidth profile isSigned width) <|> ((typesWithNames profile isSigned).filter fun type => width ≤ profile.integers.width type).foldl (fun (found : Option IntegerType) type => match found with
    | some other => if (integerExtent profile type).size < (integerExtent profile other).size then some type else found
    | none => some type) none

/-- The type with at least so many bits that the implementation takes for the fastest one (C23 7.22.2.4p1, 7.22.2.4p2). -/
def fastOfWidth (profile : Profile) (isSigned : Bool) (width : Nat) : Option IntegerType :=
  match profile.library.fast width with
  | some own => if width ≤ profile.integers.width own then some (if isSigned then own.toSigned else own.toUnsigned) else leastOfWidth profile isSigned width
  | none => leastOfWidth profile isSigned width

/-- The widths for which there are types with names: the four that every implementation has (C23 7.22.2.3p4/1, 7.22.2.3p4/2, 7.22.2.4p3/1, 7.22.2.4p3/2, 7.22.2.1p2, 7.22.2.3p4/3, 7.22.2.4p3/3), and those of its own types. -/
def widthsWithNames (profile : Profile) : List Nat :=
  (([8, 16, 32, 64] ++ (typesWithNames profile true).map profile.integers.width).eraseDups.toArray.qsort (· < ·)).toList

/-- The names of <stdint.h> for the types of each width, with these types (C23 7.22.2.1p1, 7.22.2.1p2, 7.22.2.2, 7.22.2.3, 7.22.2.4). -/
def typesByWidth (profile : Profile) (hasFast : Bool) : List (String × String × IntegerType) :=
  (widthsWithNames profile).flatMap fun width => [true, false].flatMap fun isSigned =>
    let (u, U) := if isSigned then ("", "") else ("u", "U")
    let named (front : String) (type : Option IntegerType) : List (String × String × IntegerType) := type.toList.map fun type => (s!"{u}int{front.toLower}{width}", s!"{U}INT{front}{width}", type)
    named "" (ofWidth profile isSigned width) ++ named "_LEAST" (leastOfWidth profile isSigned width) ++ (if hasFast then named "_FAST" (fastOfWidth profile isSigned width) else [])

/-- C23 7.22.2, 7.22.3, 7.22.4, 7.22.5 and 7.22.6, 7.22.1p1/1, 7.22.1p1/2, 7.22.1p3, 7.22.1p4/1 to 7.22.1p4/3, 7.22.1p5, 7.22.2.5p1/1 to 7.22.2.5p1/5, 7.22.2.6p1/1 to 7.22.2.6p1/5, 7.22.3.1p1/1, 7.22.3.1p1/2, 7.22.3.1p2/1 to 7.22.3.1p2/3,
7.22.3.2p1, 7.22.3.3p1, 7.22.3.4p1, 7.22.3.5p1, 7.22.3.6p1, 7.22.4.1p1, 7.22.4.1p2/1 to 7.22.4.1p2/3, 7.22.4.2p1, 7.22.4.3p1, 7.22.4.4p1, 7.22.4.5p1, 7.22.4.6p1, 7.22.5.1p1/1, 7.22.5.1p3/1 to 7.22.5.1p3/4, 7.22.5.2p1/1 to 7.22.5.2p1/3,
7.22.5.3p1/1 to 7.22.5.3p1/4, 7.22.6p1/1: the types by their widths, what they can have, and constants of them. -/
def stdintH (profile : Profile) : List String :=
  let own := profile.integers
  -- C23 7.22.6p1/2: for some types a program doesn't know whether they are signed, and finds a minimum in either case.
  let limits (front : String) (type : IntegerType) (canBeEither : Bool := false) : List String :=
    [define (front ++ "_WIDTH") (toString (own.width type)), define (front ++ "_MAX") (constant profile type (own.greatestOf type))]
      ++ (if own.isSigned type || canBeEither then [define (front ++ "_MIN") (constant profile type (own.least type))] else [])
  let suffix (type : IntegerType) : String := ((constant profile type 1).drop 1).toString
  let constantOf (name : String) (type : IntegerType) : String := define s!"{name}_C(value)" (let own := suffix type; if own = "" then "value" else "value##" ++ own)
  [version "STDINT"] ++ ((typesByWidth profile true).flatMap fun (name, macro_, type) =>
      typedef (name ++ "_t") type :: limits macro_ type ++ (if (macro_.splitOn "_LEAST").length = 2 then [constantOf (macro_.replace "_LEAST" "") type] else []))
    ++ [typedef "intptr_t" own.addresses, typedef "uintptr_t" own.addresses.toUnsigned, typedef "intmax_t" own.greatest, typedef "uintmax_t" own.greatest.toUnsigned]
    ++ limits "INTPTR" own.addresses ++ limits "UINTPTR" own.addresses.toUnsigned ++ limits "INTMAX" own.greatest ++ limits "UINTMAX" own.greatest.toUnsigned
    ++ limits "PTRDIFF" own.differences ++ limits "SIG_ATOMIC" own.signals true ++ limits "SIZE" own.sizes ++ limits "WCHAR" own.wideCharacters true ++ limits "WINT" own.wideOrEnd true
    ++ [constantOf "INTMAX" own.greatest, constantOf "UINTMAX" own.greatest.toUnsigned]

/-- The length modifier for an integer type in a format (C23 7.23.6.2p7, 7.8.2p1/5). -/
def modifier (profile : Profile) : IntegerType → String
  | .extended isSigned number => s!"w{profile.integers.width (.extended isSigned number)}"
  | .standard _ .signedChar => "hh"
  | .standard _ .short => "h"
  | .standard _ .long => "l"
  | .standard _ .longLong => "ll"
  | _ => ""

/-- C23 7.8, 7.8.1p1, 7.8.1p2/1 to 7.8.1p2/3, 7.8.1p3/1 to 7.8.1p3/4, 7.8.2p1/1 to 7.8.2p1/3, 7.8.2p2/1, 7.8.2p2/2, 7.8.2p3/1, 7.8.2p3/2, 7.8.2p4/1 to 7.8.2p4/3, 7.8.2p5/1, 7.8.2p5/2, 7.8.2p6/1, 7.8.2p6/2, 7.8.2p7 -/
def inttypesH (profile : Profile) : List String :=
  let own := profile.integers
  let all (name : String) (type : IntegerType) : List String :=
    ((["d", "i", "b"] ++ (if profile.library.convertsB then ["B"] else []) ++ ["o", "u", "x", "X"]).map fun letter => define ("PRI" ++ letter ++ name) ("\"" ++ modifier profile type ++ letter ++ "\""))
      ++ (["d", "i", "b", "o", "u", "x"].map fun letter => define ("SCN" ++ letter ++ name) ("\"" ++ modifier profile type ++ letter ++ "\""))
  let widths := (typesByWidth profile true).flatMap fun (_, macro_, type) => if macro_.startsWith "U" then [] else all ((macro_.drop 3).toString.replace "_" "") type
  ["#include <stdint.h>", version "INTTYPES", "typedef struct __iso_imaxdiv { intmax_t quot; intmax_t rem; } imaxdiv_t;"] ++ widths ++ all "MAX" own.greatest ++ all "PTR" own.addresses

/-- C23 7.11.1, 7.11.1p1, 7.11.1p2/1 to 7.11.1p2/5, 7.11.1p2/7, 7.11.1p3/1 to 7.11.1p3/4: the members that `localeconv` fills. -/
def localeH : List String :=
  [null, define "LC_ALL" "6", define "LC_COLLATE" "3", define "LC_CTYPE" "0", define "LC_MONETARY" "4", define "LC_NUMERIC" "1", define "LC_TIME" "2",
    "struct lconv { char *decimal_point, *thousands_sep, *grouping, *int_curr_symbol, *currency_symbol, *mon_decimal_point, *mon_thousands_sep, *mon_grouping, *positive_sign, *negative_sign; "
      ++ "char int_frac_digits, frac_digits, p_cs_precedes, p_sep_by_space, n_cs_precedes, n_sep_by_space, p_sign_posn, n_sign_posn, int_p_cs_precedes, int_p_sep_by_space, int_n_cs_precedes, int_n_sep_by_space, int_p_sign_posn, "
      ++ "int_n_sign_posn; };"]

/-- C23 7.13.1. The object has the number of what `setjmp` has saved (C23 7.13.1p1, 7.13.1p2/1 to 7.13.1p2/3, 7.13.1p3/1 to 7.13.1p3/3). -/
def setjmpH : List String :=
  [version "SETJMP", "typedef struct __iso_jump { unsigned long __iso_number; unsigned long __iso_rest[24]; } jmp_buf[1];", "int __iso_setjmp(jmp_buf);", define "setjmp(env)" "__iso_setjmp(env)"]

/-- C23 7.14.1p3/1 to 7.14.1p3/3, 7.14.1p1, 7.14.1p2/1 to 7.14.1p2/3 -/
def signalH (profile : Profile) : List String :=
  [typedef "sig_atomic_t" profile.integers.signals, define "SIG_DFL" "((void (*)(int))0)", define "SIG_IGN" "((void (*)(int))1)", define "SIG_ERR" "((void (*)(int))-1)"] ++ profile.library.signals.map fun (name, number) => define name (toString number)

/-- What a `va_list` is a structure of (C23 7.16.1p4). -/
def argumentsState : String := "{ unsigned long __iso_call; unsigned long __iso_next; unsigned long __iso_rest; }"

/-- C23 7.16.1, 7.16.2.1p1/1, 7.16.2.5p4/1, 7.16.2.5p7/1, 7.16.2.5p7/3 to 7.16.2.5p7/5, 7.16.1p1, 7.16.1p2/1 to 7.16.1p2/3, 7.16.1p4/1 to 7.16.1p4/3 -/
def stdargH : List String :=
  [version "STDARG", "typedef struct __iso_va_list " ++ argumentsState ++ " va_list[1];", "void __iso_va_start(va_list);", "void *__iso_va_next(va_list, int, ...);",
    "void __iso_va_copy(va_list, va_list);", "void __iso_va_end(va_list);", define "va_start(ap, ...)" "__iso_va_start(ap)", define "va_arg(ap, type)" "(*__iso_va_arg(ap, (typeof(type) *)0))",
    define "va_copy(dest, src)" "__iso_va_copy(dest, src)", define "va_end(ap)" "__iso_va_end(ap)"]

/-- A generic function of C23 7.18 for its argument: one for each width of the standard types, which a bit-precise type with the same width has, too (C23 7.18.3p2/3, 7.18.3p2/5, 7.18.3p2/6, 7.18.4p2/2 to 7.18.4p2/6, 7.18.5p2/2 to
7.18.5p2/6, 7.18.6p2/2 to 7.18.6p2/6, 7.18.7p2/3 to 7.18.7p2/7, 7.18.8p2/3 to 7.18.8p2/7, 7.18.9p2/3 to 7.18.9p2/7, 7.18.10p2/3 to 7.18.10p2/7, 7.18.11p3/1 to 7.18.11p3/5, 7.18.12p2/2 to 7.18.12p2/6, 7.18.13p2/2 to 7.18.13p2/5, 7.18.14p3/3
to 7.18.14p3/7, 7.18.15p3/3 to 7.18.15p3/6, 7.18.16p3/2 to 7.18.16p3/5, 7.18.3p2/2). -/
def ofBits (profile : Profile) (name : String) (isSameType : Bool) : String :=
  let widths := [("uc", "unsigned char", IntegerType.unsignedChar), ("us", "unsigned short", .unsignedShort), ("ui", "unsigned int", .unsignedInt), ("ul", "unsigned long", .unsignedLong), ("ull", "unsigned long long", .unsignedLongLong)]
  let arm (type suffix : String) : String := s!"{type}: {if isSameType then s!"({type})" else ""}{name}_{suffix}(value)"
  let standard := widths.map fun (suffix, type, _) => arm type suffix
  let precise := (widths.foldl (fun (found : List (Nat × String)) (suffix, _, type) =>
    let width := profile.integers.width type
    if found.any (·.1 = width) then found else found ++ [(width, suffix)]) []).map fun (width, suffix) => arm s!"unsigned _BitInt({width})" suffix
  let extended := (List.range profile.integers.extended.length).flatMap fun number =>
    let (own, width) := (IntegerType.extendedName false number, profile.integers.extended.getD number 0)
    arm own s!"x{number}" :: if (widths.any fun (_, _, type) => profile.integers.width type = width) || (profile.integers.extended.take number).contains width then [] else [arm s!"unsigned _BitInt({width})" s!"x{number}"]
  -- For any other type the text has no result, and that is no constraint (C23 7.18.3p2/2 and the same sentence of the others).
  let clause := ((prototypes.find? (·.name = name)).map (·.place.clause)).getD "7.18.3"
  let paragraph := if ["7.18.11", "7.18.14", "7.18.15", "7.18.16"].contains clause then 3 else 2
  let other := s!"default: __iso_no_bits({(clause.drop 5).toString}, {paragraph})"
  define (name ++ "(value)") ("(_Generic((value), " ++ ", ".intercalate (standard ++ precise ++ extended ++ [other]) ++ "))")

/-- C23 7.18.1, 7.18.2. Another order of bytes than the two of the text has a number of its own (C23 7.18.2p3/3, 7.18.1p1/1, 7.18.1p2/1 to 7.18.1p2/3, 7.18.2p2/1 to 7.18.2p2/8, 7.18.2p3/1, 7.18.2p3/2, 7.18.2p3/4). -/
def stdbitH (profile : Profile) : List String :=
  let names := ["leading_zeros", "leading_ones", "trailing_zeros", "trailing_ones", "first_leading_zero", "first_leading_one", "first_trailing_zero", "first_trailing_one", "count_zeros", "count_ones", "has_single_bit", "bit_width"].map ("stdc_" ++ ·)
  let sameType := ["stdc_bit_floor", "stdc_bit_ceil"]
  -- C23 7.18.1p1/2: of <stdint.h> the names of some types, and nothing else.
  [version "STDBIT", size profile] ++ ((typesByWidth profile false).map fun (name, _, type) => typedef (name ++ "_t") type)
    ++ ((List.range profile.integers.extended.length).flatMap fun number =>
      (names.map fun name => s!"unsigned {name}_x{number}({IntegerType.extendedName false number});") ++ sameType.map fun name => s!"{IntegerType.extendedName false number} {name}_x{number}({IntegerType.extendedName false number});")
    ++ [define "__STDC_ENDIAN_LITTLE__" "1234", define "__STDC_ENDIAN_BIG__" "4321",
    define "__STDC_ENDIAN_NATIVE__" (match profile.storage.order with | .little => "__STDC_ENDIAN_LITTLE__" | .big => "__STDC_ENDIAN_BIG__" | .other _ => "3412")]
    ++ (names.map fun name => ofBits profile name false) ++ (sameType.map fun name => ofBits profile name true)

/-- C23 7.20. What the operands and the result are is known by their types (C23 7.20.1p1, 7.20.1p2/1 to 7.20.1p2/3). -/
def stdckdintH : List String :=
  [version "STDCKDINT", "_Bool __iso_checked(int, ...);", define "ckd_add(result, a, b)" "((_Bool)__iso_ckd(0, (result), (a), (b)))", define "ckd_sub(result, a, b)" "((_Bool)__iso_ckd(1, (result), (a), (b)))",
    define "ckd_mul(result, a, b)" "((_Bool)__iso_ckd(2, (result), (a), (b)))"]

/-- A pointer that a generic search function returns: to something `const` where its array is (C23 7.26.5.1p1/1 to 7.26.5.1p1/4). `call` has the array as `s` (C23 7.26.5.1p3, 7.31.4.6.1p1/1 to 7.31.4.6.1p1/4, 7.31.4.6.1p3). -/
def sameQualification (name parameters call void : String) : String :=
  define s!"{name}({parameters})" s!"(_Generic(1 ? (s) : (void *)1, const void *: (const {void} *){name}({call}), default: {name}({call})))"

/-- C23 7.26.1, 7.26.5.1, 7.26.1p2/1 to 7.26.1p2/3, 7.26.1p1/1 to 7.26.1p1/3, 7.26.5.1p2/1 to 7.26.5.1p2/3 -/
def stringH (profile : Profile) : List String :=
  [version "STRING", null, size profile, "void *memchr(const void *, int, size_t);", "char *strchr(const char *, int);", "char *strpbrk(const char *, const char *);", "char *strrchr(const char *, int);",
    "char *strstr(const char *, const char *);", sameQualification "memchr" "s, c, n" "(s), (c), (n)" "void", sameQualification "strchr" "s, c" "(s), (c)" "char", sameQualification "strpbrk" "s, t" "(s), (t)" "char",
    sameQualification "strrchr" "s, c" "(s), (c)" "char", sameQualification "strstr" "s, t" "(s), (t)" "char"]

/-- C23 7.24.1, 7.24.6.2p5/1 to 7.24.6.2p5/7, 7.24.1p2, 7.24.1p1, 7.24.1p3/1 to 7.24.1p3/7, 7.24.1p4/1 to 7.24.1p4/8, 7.24.1p5/1, 7.24.1p5/3 -/
def stdlibH (profile : Profile) : List String :=
  [version "STDLIB", null, size profile, wide profile, "typedef struct __iso_div { int quot; int rem; } div_t;", "typedef struct __iso_ldiv { long quot; long rem; } ldiv_t;",
    "typedef struct __iso_lldiv { long long quot; long long rem; } lldiv_t;", "typedef struct __iso_once { int __iso_state; } once_flag;", define "ONCE_FLAG_INIT" "{ 0 }", define "EXIT_FAILURE" "1", define "EXIT_SUCCESS" "0",
    define "RAND_MAX" (toString profile.library.greatestRandom), "size_t __iso_mb_cur_max(void);", define "MB_CUR_MAX" "(__iso_mb_cur_max())", "void call_once(once_flag *, void (*)(void));",
    "void *bsearch(const void *, const void *, size_t, size_t, int (*)(const void *, const void *));",
    define "bsearch(key, s, count, size, compare)" "(_Generic(1 ? (s) : (void *)1, const void *: (const void *)bsearch((key), (s), (count), (size), (compare)), default: bsearch((key), (s), (count), (size), (compare))))"]

/-- C23 7.23.1, 7.23.1p1, 7.23.2p9/2, 7.23.3p15, 7.23.4.4p6, 7.23.1p2/1 to 7.23.1p2/3, 7.23.1p3/1 to 7.23.1p3/5, 7.23.1p4/1 to 7.23.1p4/8, 7.23.1p4/10 to 7.23.1p4/24 -/
def stdioH (profile : Profile) : List String :=
  [version "STDIO", null, size profile, "typedef struct __iso_file { unsigned long __iso_number; unsigned long __iso_rest[26]; } FILE;",
    "typedef struct __iso_position { long __iso_place; unsigned __iso_shift[2]; } fpos_t;", "extern FILE __iso_streams[3];", define "stdin" "(&__iso_streams[0])", define "stdout" "(&__iso_streams[1])",
    define "stderr" "(&__iso_streams[2])", define "_IOFBF" "0", define "_IOLBF" "1", define "_IONBF" "2", define "BUFSIZ" "8192", define "EOF" "(-1)", define "FOPEN_MAX" "16", define "FILENAME_MAX" "4096",
    define "L_tmpnam" "20", define "TMP_MAX" "238328", define "SEEK_SET" "0", define "SEEK_CUR" "1", define "SEEK_END" "2", define "_PRINTF_NAN_LEN_MAX" (toString profile.library.longestNan)]

/-- C23 7.29.1, 7.29.1p1/1, 7.29.1p2/1 to 7.29.1p2/5, 7.29.1p2/7, 7.29.1p5/2 to 7.29.1p5/4, 7.29.1p6/1, 7.29.1p4/1 to 7.29.1p4/7 -/
def timeH (profile : Profile) : List String :=
  [version "TIME", null, size profile, typedef "clock_t" profile.integers.clocks, typedef "time_t" profile.integers.times, s!"struct timespec \{ time_t tv_sec; {spell profile.integers.nanoseconds} tv_nsec; };",
    "struct tm { int tm_sec, tm_min, tm_hour, tm_mday, tm_mon, tm_year, tm_wday, tm_yday, tm_isdst; };", define "CLOCKS_PER_SEC" s!"((clock_t){profile.library.clocksPerSecond})"] 
    ++ profile.library.timeBases.flatMap fun (name, number, _) =>
      -- C23 7.29.1p3/4
      if name ≠ "TIME_THREAD_ACTIVE" then [define name (toString number)] else if profile.translation.hasThreads then ["int __iso_thread_base(void);", define name "(__iso_thread_base())"] else []

/-- `mbstate_t`, which has what was read of a character that isn't whole yet (C23 7.31.1p3). -/
def multibyteState : String := "typedef struct __iso_shift { int __iso_count; unsigned __iso_value; } mbstate_t;"

/-- C23 7.30.1, 7.30.1p1, 7.30.1p2/1 to 7.30.1p2/3, 7.30.1p3/1 to 7.30.1p3/7 -/
def ucharH (profile : Profile) : List String :=
  [version "UCHAR", size profile, multibyteState, typedef "char8_t" .unsignedChar, typedef "char16_t" profile.integers.characters16, typedef "char32_t" profile.integers.characters32]

/-- C23 7.31.1, 7.31.4.6.1, 7.31.1p2/1 to 7.31.1p2/3, 7.31.4.1p1/1, 7.31.6.1p1, 7.31.4.6.1p2/1 to 7.31.4.6.1p2/3, 7.31.1p1, 7.31.1p3/1, 7.31.1p3/2, 7.31.1p3/4 to 7.31.1p3/7, 7.31.1p4/1 to 7.31.1p4/3, 7.31.1p5/1 to 7.31.1p5/6 -/
def wcharH (profile : Profile) : List String :=
  let own := profile.integers
  [version "WCHAR", null, size profile, wide profile, multibyteState, typedef "wint_t" own.wideOrEnd, "struct tm;", define "WEOF" "((wint_t)-1)",
    define "WCHAR_WIDTH" (toString (own.width own.wideCharacters)), define "WCHAR_MAX" (constant profile own.wideCharacters (own.greatestOf own.wideCharacters)),
    define "WCHAR_MIN" (constant profile own.wideCharacters (own.least own.wideCharacters)), "wchar_t *wcschr(const wchar_t *, wchar_t);", "wchar_t *wcspbrk(const wchar_t *, const wchar_t *);",
    "wchar_t *wcsrchr(const wchar_t *, wchar_t);", "wchar_t *wcsstr(const wchar_t *, const wchar_t *);", "wchar_t *wmemchr(const wchar_t *, wchar_t, size_t);", sameQualification "wcschr" "s, c" "(s), (c)" "wchar_t",
    sameQualification "wcspbrk" "s, t" "(s), (t)" "wchar_t", sameQualification "wcsrchr" "s, c" "(s), (c)" "wchar_t", sameQualification "wcsstr" "s, t" "(s), (t)" "wchar_t",
    sameQualification "wmemchr" "s, c, n" "(s), (c), (n)" "wchar_t"]

/-- C23 7.32.1, 7.32.2.1p1, 7.32.1p1, 7.32.1p2/1, 7.32.1p2/2, 7.32.1p2/4, 7.32.1p3, 7.32.1p4/1 to 7.32.1p4/5 -/
def wctypeH (profile : Profile) : List String :=
  [typedef "wint_t" profile.integers.wideOrEnd, "typedef unsigned long wctype_t;", "typedef const int *wctrans_t;", define "WEOF" "((wint_t)-1)"]

/-- C23 7.6.1. The flags are those of the architecture, and so are the directions of rounding (C23 7.6.1p1/1, 7.6.1p5, 7.6.1p6/1 to 7.6.1p6/3, 7.6.1p7/1 to 7.6.1p7/3, 7.6.1p8/1 to 7.6.1p8/3, 7.6.1p9/1 to 7.6.1p9/5, 7.6.1p11/1 to 7.6.1p11/4,
7.6.1p12/1 to 7.6.1p12/4, 7.6.1p13/1 to 7.6.1p13/5, 7.6.1p14/1 to 7.6.1p14/3, 7.6.1p14/5, 7.6.1p17/1 to 7.6.1p17/5, 7.12.1p20/9, F.2.2p8/1, F.2.2p8/2). -/
def fenvH (profile : Profile) : List String :=
  [version "FENV", "typedef struct __iso_environment { unsigned __iso_flags, __iso_rounding, __iso_decimal, __iso_rest[5]; } fenv_t;", "typedef struct __iso_modes { unsigned __iso_rounding, __iso_decimal; } femode_t;",
    "typedef unsigned short fexcept_t;", define "FE_INVALID" "1", define "FE_DIVBYZERO" "4", define "FE_OVERFLOW" "8", define "FE_UNDERFLOW" "16", define "FE_INEXACT" "32", define "FE_ALL_EXCEPT" "61",
    define "FE_TONEAREST" "0", define "FE_DOWNWARD" "1024", define "FE_UPWARD" "2048", define "FE_TOWARDZERO" "3072", define "FE_DFL_ENV" "((const fenv_t *)-1)", define "FE_DFL_MODE" "((const femode_t *)-1)"]
    -- C23 F.2.2p8
    ++ (if profile.floating.signalsNans then [define "FE_SNANS_ALWAYS_SIGNAL" "1"] else [])
    ++ (if profile.floating.hasTiesAway then [define "FE_TONEARESTFROMZERO" "4096"] else [])
    ++ (if profile.floating.hasDecimal then
      [define "FE_DEC_TONEAREST" "0", define "FE_DEC_TOWARDZERO" "1", define "FE_DEC_UPWARD" "2", define "FE_DEC_DOWNWARD" "3", define "FE_DEC_TONEARESTFROMZERO" "4"] else [])

/-- A classification or a comparison: which function it is the translation finds by the types of the arguments, and calls with their values in that type (C23 7.12.4.2p2/2, 7.12.18.1p1, 7.1.4p1/8, 7.1.4p1/9). -/
def ofRealTypes (name : String) (count : Nat) : String :=
  let names := ["x", "y"].take count
  define s!"{name}({", ".intercalate names})" s!"(__iso_real_{name}({", ".intercalate (names.map fun name => s!"({name})")}))"

/-- The prototypes of these. -/
def realPrototypes (profile : Profile) (name : String) (count : Nat) : List String :=
  let types := [("float", "f"), ("double", ""), ("long double", "l")] ++ (if profile.floating.hasDecimal then [("_Decimal32", "d32"), ("_Decimal64", "d64"), ("_Decimal128", "d128")] else [])
    ++ profile.floating.further.map fun type => (type.words, suffixOf type)
  types.map fun (type, suffix) => s!"int __iso_{name}{suffix}({", ".intercalate (List.replicate count type)});"

/-- The macros whose arguments have any real floating type: those of C23 7.12.4, and those of 7.12.18. -/
def classifications : List String := ["fpclassify", "iscanonical", "isfinite", "isinf", "isnan", "isnormal", "signbit", "issignaling", "issubnormal", "iszero"]
def comparisons : List String := ["isgreater", "isgreaterequal", "isless", "islessequal", "islessgreater", "isunordered", "iseqsig"]

/-- Whether <math.h> has a macro `FP_FAST_…` without being asked: those of 7.12.1, and not those that Annex H adds for its types (C23 7.12.1p14 to 7.12.1p17, H.8p1). -/
def isFastOfMath (name : String) : Bool :=
  let isOperation (text : String) : Bool := ["ADD", "SUB", "MUL", "DIV", "FMA", "SQRT"].contains text
  let behind (front : String) (rest : List String) : Bool := rest.any fun suffix => name.startsWith front && name.endsWith suffix && isOperation ((name.drop front.length).dropEnd suffix.length).toString
  behind "" ["", "F", "L", "D32", "D64", "D128"] && name.startsWith "FMA" || behind "F" ["", "L"] || behind "D" ["L"] || behind "D32" ["D64", "D128"] || behind "D64" ["D128"]

/-- The types in which operations of a type are done, and the infinities of Annex H (C23 H.11.1p6/1 to H.11.1p6/15, H.11.1p7, H.11.2p2/1 to H.11.2p2/3, H.11.1p2/1, H.11.1p5/1, H.11.1p5/2, H.11.2p1, H.11.2p3/1 to H.11.2p3/3, H.11.2p5/1 to
H.11.2p5/3, H.11.2p6/1 to H.11.2p6/3, H.11.2p7/1 to H.11.2p7/3, H.11.2p8/1 to H.11.2p8/3, H.11.2p4). -/
def furtherOfMath (profile : Profile) : List String :=
  let own := profile.floating
  let of (type : FloatingType) : String := (type.evaluated profile).words
  let all := own.further ++ (if own.hasDecimal then [.decimal32, .decimal64, .decimal128] else [])
  let interchange := all.filter fun type => match type with | .extended _ | .decimalExtended _ => false | _ => true
  if all.isEmpty then [] else (s!"typedef {of .longDouble} long_double_t;" :: (interchange.map fun type => s!"typedef {of type} {type.words}_t;")
    ++ all.map (fun type => define ("HUGE_VAL_" ++ (suffixOf type).toUpper) (infinityOf type.suffix))
    -- C23 H.11.2p3 to H.11.2p8
    ++ (own.fast.filter (!isFastOfMath ·)).map fun name => define ("FP_FAST_" ++ name) "1")

/-- C23 7.12.1, 7.12.1p1/1, 7.12.1p2, 7.12.1p3/1 to 7.12.1p3/3, 7.12.1p3/5, 7.12.1p4/1 to 7.12.1p4/4, 7.12.1p5/1 to 7.12.1p5/6, 7.12.1p6/1 to 7.12.1p6/7, 7.12.1p7/1 to 7.12.1p7/4, 7.12.1p8/1 to 7.12.1p8/3, 7.12.1p9/1 to 7.12.1p9/4,
7.12.1p10/1 to 7.12.1p10/3, 7.12.1p12/1 to 7.12.1p12/5, 7.12.1p13/1 to 7.12.1p13/4, 7.12.1p18/1 to 7.12.1p18/5, 7.12.1p19/1 to 7.12.1p19/5, 7.12.1p20/1 to 7.12.1p20/7, F.10.1p2, F.10.1p5 -/
def mathH (profile : Profile) : List String :=
  let own := profile.floating
  let of (type : FloatingType) : String := (type.evaluated profile).words
  -- C23 7.12.1p3/4, 7.12.1p4/5; where the method is negative they are as where it is 0.
  [version "MATH", s!"typedef {of .float} float_t;", s!"typedef {of .double} double_t;", define "HUGE_VAL" (infinityOf ""), define "HUGE_VALF" (infinityOf "F"), define "HUGE_VALL" (infinityOf "L"),
    define "INFINITY" (infinityOf "F"), define "NAN" (nanOf "F"), define "FP_NAN" "0", define "FP_INFINITE" "1", define "FP_ZERO" "2", define "FP_SUBNORMAL" "3", define "FP_NORMAL" "4", define "FP_INT_UPWARD" "0",
    define "FP_INT_DOWNWARD" "1", define "FP_INT_TOWARDZERO" "2", define "FP_INT_TONEARESTFROMZERO" "3", define "FP_INT_TONEAREST" "4", define "FP_ILOGB0" "(-2147483647 - 1)", define "FP_ILOGBNAN" "(-2147483647 - 1)",
    define "FP_LLOGB0" (constant profile .long (profile.integers.least .long)), define "FP_LLOGBNAN" (constant profile .long (profile.integers.least .long)), define "MATH_ERRNO" "1", define "MATH_ERREXCEPT" "2",
    define "math_errhandling" (toString ((if profile.library.mathSetsErrno then 1 else 0) + (if profile.library.mathRaises || own.isIec60559 then 2 else 0)))]
    ++ (if own.hasDecimal then
      whenAsked [s!"typedef {of .decimal32} _Decimal32_t;", s!"typedef {of .decimal64} _Decimal64_t;", define "HUGE_VAL_D32" (infinityOf "DF"), define "HUGE_VAL_D64" (infinityOf "DD"), define "HUGE_VAL_D128" (infinityOf "DL")]
        ++ [define "DEC_INFINITY" (infinityOf "DF"), define "DEC_NAN" (nanOf "DF")] else [])
    -- C23 7.12.1p14/8, 7.12.1p16/6
    ++ (own.fast.filter isFastOfMath).map (fun name => define ("FP_FAST_" ++ name) "1")
    ++ (classifications.flatMap fun name => ofRealTypes name 1 :: realPrototypes profile name 1) ++ (comparisons.flatMap fun name => ofRealTypes name 2 :: realPrototypes profile name 2)

/-- C23 7.3.1, 7.3.1p1, 7.3.1p3/1 to 7.3.1p3/3, 7.3.1p5/1 to 7.3.1p5/5, 7.3.1p6/1 to 7.3.1p6/5, 7.3.1p7/1, 7.3.1p7/2, 7.3.1p7/4, G.6.1p1/1 to G.6.1p1/7 -/
def complexH (profile : Profile) : List String :=
  [version "COMPLEX", define "complex" "_Complex", define "_Complex_I" "(__iso_complex(0.0F, 1.0F))",
    -- C23 7.3.1p7/3, G.6.1p1/8
    define "I" (if profile.floating.hasImaginary then "_Imaginary_I" else "_Complex_I"), define "CMPLX(x, y)" "(__iso_complex((double)(x), (double)(y)))",
    define "CMPLXF(x, y)" "(__iso_complex((float)(x), (float)(y)))", define "CMPLXL(x, y)" "(__iso_complex((long double)(x), (long double)(y)))"]
    ++ (if profile.floating.hasImaginary then [define "imaginary" "_Imaginary", define "_Imaginary_I" "(__iso_imaginary(1.0F))"] else [])

/-- C23 7.28.1, 7.28.1p1, 7.28.1p2, 7.28.1p3/1 to 7.28.1p3/4, 7.28.1p4/1 to 7.28.1p4/15, 7.28.1p5/1 to 7.28.1p5/17 -/
def threadsH (profile : Profile) : List String :=
  ["#include <time.h>", "typedef struct __iso_condition { unsigned long __iso_number; unsigned long __iso_rest[5]; } cnd_t;", "typedef unsigned long thrd_t;", "typedef unsigned tss_t;",
    "typedef struct __iso_mutex { unsigned long __iso_number; unsigned long __iso_rest[4]; } mtx_t;", "typedef void (*tss_dtor_t)(void *);", "typedef int (*thrd_start_t)(void *);",
    "typedef struct __iso_once { int __iso_state; } once_flag;", define "ONCE_FLAG_INIT" "{ 0 }", define "TSS_DTOR_ITERATIONS" (toString profile.library.destructorRounds), "enum { mtx_plain = 0, mtx_recursive = 1, mtx_timed = 2 };",
    "enum { thrd_success = 0, thrd_busy = 1, thrd_error = 2, thrd_nomem = 3, thrd_timedout = 4 };",
    -- <stdlib.h> has it, too (C23 7.24.1p5).
    "void call_once(once_flag *, void (*)(void));"]

/-- The names of the atomic types, and the direct types (C23 7.17.6p1/1 to 7.17.6p1/3, Table 7.6). -/
def atomicTypes (profile : Profile) : List (String × IntegerType) :=
  let own := profile.integers
  [("bool", .bool), ("char", .char), ("schar", .signedChar), ("uchar", .unsignedChar), ("short", .short), ("ushort", .unsignedShort), ("int", .int), ("uint", .unsignedInt), ("long", .long), ("ulong", .unsignedLong), ("llong", .longLong),
    ("ullong", .unsignedLongLong), ("char8_t", .unsignedChar), ("char16_t", own.characters16), ("char32_t", own.characters32), ("wchar_t", own.wideCharacters)]
  ++ ([8, 16, 32, 64].flatMap fun width => [true, false].flatMap fun isSigned =>
    let front := if isSigned then "int" else "uint"
    ((leastOfWidth profile isSigned width).toList.map fun type => (s!"{front}_least{width}_t", type)) ++ (fastOfWidth profile isSigned width).toList.map fun type => (s!"{front}_fast{width}_t", type))
  ++ [("intptr_t", own.addresses), ("uintptr_t", own.addresses.toUnsigned), ("size_t", own.sizes), ("ptrdiff_t", own.differences), ("intmax_t", own.greatest), ("uintmax_t", own.greatest.toUnsigned)]

/-- C23 7.17.1. What a generic function does is known by the type of the object, so that the translation has it (C23 7.17.1p7/1); without an order it has that of `memory_order_seq_cst` (C23 7.17.1p6/6, 7.17.5.1p1/1, 7.17.8.1p4/1, 7.17.1p1,
7.17.1p3/1 to 7.17.1p3/3, 7.17.1p4/1 to 7.17.1p4/5, 7.17.1p5/1 to 7.17.1p5/5). -/
def stdatomicH (profile : Profile) : List String :=
  let own := profile.integers
  let locks : List (String × IntegerType) :=
    [("BOOL", .bool), ("CHAR", .char), ("CHAR8_T", .unsignedChar), ("CHAR16_T", own.characters16), ("CHAR32_T", own.characters32), ("WCHAR_T", own.wideCharacters), ("SHORT", .short), ("INT", .int), ("LONG", .long), ("LLONG", .longLong)]
  let both (name parameters call : String) : List String :=
    [define s!"{name}({parameters})" s!"__iso_{name}({call}, memory_order_seq_cst)", define s!"{name}_explicit({parameters}, order)" s!"__iso_{name}({call}, (order))"]
  [version "STDATOMIC",
    "typedef enum memory_order { memory_order_relaxed = 0, memory_order_consume = 1, memory_order_acquire = 2, memory_order_release = 3, memory_order_acq_rel = 4, memory_order_seq_cst = 5 } memory_order;",
    "typedef struct __iso_flag { _Atomic(bool) __iso_set; } atomic_flag;", define "ATOMIC_FLAG_INIT" "{ 0 }"]
    ++ (locks.map fun (name, type) => define s!"ATOMIC_{name}_LOCK_FREE" (toString (profile.storage.lockFree (integerExtent profile type).size)))
    ++ [define "ATOMIC_POINTER_LOCK_FREE" (toString (profile.storage.lockFree profile.storage.pointer.1))]
    ++ ((atomicTypes profile).map fun (name, direct) => s!"typedef _Atomic({spell direct}) atomic_{name};")
    ++ [define "kill_dependency(y)" "__iso_kill_dependency(y)", define "atomic_init(obj, value)" "__iso_atomic_init((obj), (value))", define "atomic_is_lock_free(obj)" "__iso_atomic_is_lock_free(obj)"]
    ++ both "atomic_store" "object, desired" "(object), (desired)" ++ both "atomic_load" "object" "(object)" ++ both "atomic_exchange" "object, desired" "(object), (desired)"
    ++ (["strong", "weak"].flatMap fun kind =>
      let name := s!"atomic_compare_exchange_{kind}"
      [define s!"{name}(object, expected, desired)" s!"__iso_{name}((object), (expected), (desired), memory_order_seq_cst, memory_order_seq_cst)",
        define s!"{name}_explicit(object, expected, desired, success, failure)" s!"__iso_{name}((object), (expected), (desired), (success), (failure))"])
    ++ ["add", "sub", "or", "xor", "and"].flatMap fun key => both s!"atomic_fetch_{key}" "object, operand" "(object), (operand)"

/-- C23 7.25, 7.25p1/1 to 7.25p1/3, 7.25p2 -/
def stdnoreturnH : List String := [define "noreturn" "_Noreturn"]

/-- C23 7.19, 7.19p1 -/
def stdboolH : List String := [define "__bool_true_false_are_defined" "1"]

/-- A macro of <tgmath.h>: `Generic.lean` finds its function by the types of the arguments (C23 7.27p4). -/
def genericMacro (name : String) : String := define s!"{name}(...)" s!"__iso_tg_{name}(__VA_ARGS__)"

/-- C23 7.27, 7.27p1, 7.27p2: a macro for each name, which the translation knows by the types of its arguments. -/
def tgmathH : List String :=
  let macros (names : List String) : List String := names.map genericMacro
  let narrowing (further : List FloatingType) : List String := (narrowingNames further).map (·.1)
  ["#include <math.h>", "#include <complex.h>", version "TGMATH"] ++ macros (typeGeneric ++ narrowing [])

/-- What the headers have for Annex K when a program asks for it (C23 K.3.2 to K.3.9, K.3.4p1, K.3.5.2.2p11, K.3.6.4.2p7/1 to K.3.6.4.2p7/3, K.3.4p2/1 to K.3.4p2/4, K.3.2p1, K.3.2p2/1 to K.3.2p2/3, K.3.3p1, K.3.3p2/1 to K.3.3p2/3,
K.3.5.1p1, K.3.5.1p2/1 to K.3.5.1p2/5, K.3.5.1p3/1 to K.3.5.1p3/5, K.3.6.1p1, K.3.6.1p2/1 to K.3.6.1p2/7, K.3.7.1p1, K.3.7.1p2/1 to K.3.7.1p2/5, K.3.8.1p1, K.3.8.1p2/1 to K.3.8.1p2/5, K.3.9.1p1, K.3.9.1p2/1 to K.3.9.1p2/5), beside the
functions. -/
def boundsOf (profile : Profile) (name : String) : List String :=
  let error := "typedef int errno_t;"
  let sizes := [size profile, "typedef size_t rsize_t;"]
  match name with
  | "errno.h" => [error]
  | "stddef.h" => sizes
  | "stdint.h" => [define "RSIZE_MAX" (constant profile profile.integers.sizes (profile.integers.greatestOf profile.integers.sizes / 2))]
  | "stdio.h" => error :: sizes ++ [define "L_tmpnam_s" "L_tmpnam", define "TMP_MAX_S" "TMP_MAX"]
  | "stdlib.h" =>
    error :: sizes ++ ["typedef void (*constraint_handler_t)(const char *restrict, void *restrict, errno_t);",
      -- C23 K.3.6.4.2p7
      define "bsearch_s(key, s, count, size, compare, context)"
        "(_Generic(1 ? (s) : (void *)1, const void *: (const void *)bsearch_s((key), (s), (count), (size), (compare), (context)), default: bsearch_s((key), (s), (count), (size), (compare), (context))))"]
  | "string.h" | "time.h" | "wchar.h" => error :: sizes
  | _ => []

/-- Whether a program has defined `__STDC_WANT_LIB_EXT1__` as 1, for a header that has something of Annex K: `__iso_ext1` says it. All such headers have to find the same there, and each time (C23 K.3.1.1p4/1, K.3.1.1p4/2). -/
def checkBounded (lines : List String) : List String :=
  if lines.isEmpty then []
  else
    let asked (defined with_ without : List String) : List String := ["#ifdef __STDC_WANT_LIB_EXT1__", "#if __STDC_WANT_LIB_EXT1__"] ++ defined ++ ["#else"] ++ with_ ++ ["#endif", "#else"] ++ without ++ ["#endif"]
    let differs (number : Nat) : List String := [s!"#if __iso_ext1 != {number}", "#error __STDC_WANT_LIB_EXT1__ was defined in another way for a header before", "#endif"]
    ["#ifndef __iso_ext1"] ++ asked [define "__iso_ext1" "1"] [define "__iso_ext1" "0"] [define "__iso_ext1" "2"] ++ ["#else"] ++ asked (differs 1) (differs 0) (differs 2) ++ ["#endif"]

/-- Something for such a program, and nothing for any other one (C23 K.3.1.1p1 to K.3.1.1p3, K.3.5.2.1p1/1, K.3.5.2.2p1/1, K.3.5.3.1p1/1, K.3.5.3.2p1/1, K.3.5.5.1p1/1, K.3.6.2.1p1/1, K.3.6.2.2p1/1, K.3.6.2.3p1/1, K.3.6.3.1p1/1,
K.3.6.4.2p1/1, K.3.6.4.3p1/1, K.3.6.5.2p1/1, K.3.7.2.1p1/1, K.3.7.2.2p1/1, K.3.7.2.3p1/1, K.3.7.2.4p1/1, K.3.7.3.1p1/1, K.3.7.3.2p1/1, K.3.7.4.1p1/1, K.3.7.5.1p1/1, K.3.7.5.2p1/1, K.3.7.5.3p1/1, K.3.7.5.4p1/1, K.3.8.3.2p1/1, K.3.8.3.3p1/1,
K.3.8.3.4p1/1, K.3.8.3.5p1/1, K.3.9.3.1.1p1/1, K.3.9.3.1.2p1/1, K.3.9.3.1.3p1/1, K.3.9.3.1.4p1/1, K.3.9.3.2.1p1/1, K.3.9.3.2.2p1/1, K.3.9.3.3.1p1/1, K.3.9.3.4.1p1/1, K.3.5.4.2p1/1, K.3.5.4.4p1/1, K.3.5.4.9p1/1, K.3.5.4.11p1/1,
K.3.9.2.1p1/1, K.3.9.2.6p1/1, K.3.9.2.11p1/1, K.3.9.2.13p1/1, K.3.5.4.6p1/1, K.3.5.4.7p1/1, K.3.5.4.13p1/1, K.3.5.4.14p1/1, K.3.9.2.3p1/1, K.3.9.2.4p1/1, K.3.9.2.8p1/1, K.3.9.2.9p1/1, K.3.5.4.3p1/1, K.3.9.2.2p1/1, K.3.5.4.5p1/1,
K.3.5.4.8p1/1, K.3.9.2.5p1/1, K.3.9.2.14p1/1, K.3.5.4.10p1/1, K.3.5.4.12p1/1, K.3.5.4.15p1/1, K.3.9.2.7p1/1, K.3.9.2.10p1/1, K.3.9.2.12p1/1, K.3.1.1p2). -/
def whenBounded (lines : List String) : List String := if lines.isEmpty then [] else "#if __iso_ext1 == 1" :: lines ++ ["#endif"]

/-- What a header has of its own, beside the functions of the text. None for a name that is no standard header (C23 7.1.2p3/1, 7.1.2p3/2, 5.2.2.3.3p1, 7.3.1p2, 7.17.1p2). -/
def own (profile : Profile) : String → Option (List String)
  | "assert.h" => some assertH
  | "complex.h" => some (complexH profile)
  | "ctype.h" => some []
  | "errno.h" => some (errnoH profile)
  | "fenv.h" => some (fenvH profile)
  | "float.h" => some (floatH profile)
  | "inttypes.h" => some (inttypesH profile)
  | "iso646.h" => some iso646H
  | "limits.h" => some (limitsH profile)
  | "locale.h" => some localeH
  | "math.h" => some (mathH profile)
  | "setjmp.h" => some setjmpH
  | "signal.h" => some (signalH profile)
  -- C23 7.15p1
  | "stdalign.h" => some []
  | "stdarg.h" => some stdargH
  | "stdatomic.h" => if profile.translation.hasAtomics then some (stdatomicH profile) else none
  | "stdbit.h" => some (stdbitH profile)
  | "stdbool.h" => some stdboolH
  | "stdckdint.h" => some stdckdintH
  | "stddef.h" => some (stddefH profile)
  | "stdint.h" => some (stdintH profile)
  | "stdio.h" => some (stdioH profile)
  | "stdlib.h" => some (stdlibH profile)
  | "stdnoreturn.h" => some stdnoreturnH
  | "string.h" => some (stringH profile)
  | "tgmath.h" => some tgmathH
  | "threads.h" => if profile.translation.hasThreads then some (threadsH profile) else none
  | "time.h" => some (timeH profile)
  | "uchar.h" => some (ucharH profile)
  | "wchar.h" => some (wcharH profile)
  | "wctype.h" => some (wctypeH profile)
  | _ => none

/-- Names in the text that stand for several types: what has one is no function, and our own lines have it. -/
def placeholders : List String := ["scalar", "real_floating", "type", "type1", "generic_value_type", "A", "C", "M", "QVoid", "QChar", "QWchar_t"]

mutual

/-- The names that are in a type. -/
def Spelled.names : Spelled → List String
  | .name words => [words]
  | .qualified _ of => of.names
  | .pointer to => to.names
  | .array of => of.names
  | .function result parameters _ => result.names ++ Spelled.namesOfAll parameters

/-- The names that are in some types. -/
def Spelled.namesOfAll : List Spelled → List String
  | [] => []
  | first :: rest => first.names ++ Spelled.namesOfAll rest

end

mutual

/-- A type with other names in it. -/
def Spelled.mapNames (change : String → String) : Spelled → Spelled
  | .name words => .name (change words)
  | .qualified qualifiers of => .qualified qualifiers (of.mapNames change)
  | .pointer to => .pointer (to.mapNames change)
  | .array of => .array (of.mapNames change)
  | .function result parameters isVariadic => .function (result.mapNames change) (Spelled.mapAll change parameters) isVariadic

/-- The same for some types. -/
def Spelled.mapAll (change : String → String) : List Spelled → List Spelled
  | [] => []
  | first :: rest => first.mapNames change :: Spelled.mapAll change rest

end

/-- Whether a header declares this function itself. What stands in Annex K is only there where a program asks for it (C23 K.3.1.1p1). -/
def Prototype.isOwn (own : Prototype) : Bool :=
  (own.type.names.any placeholders.contains) || ["va_start", "va_end", "va_copy", "va_arg", "setjmp", "unreachable", "call_once"].contains own.name || own.name.startsWith "CMPLX" || own.place.clause.startsWith "K"

/-- The functions that one of Annex H stands for: with each width that there is for N, and for M where its name has that, too (C23 H.11.1p5, H.11.4.3.1p1, H.12.4.1p1/1, H.12.4.1p1/2, H.12.5.1p1/1, H.12.5.1p1/2). Of two widths the first one
is that of the result, which is the narrower one (C23 H.11.1p4/1, H.11.1p4/2, H.9p3/1 to H.9p3/4, H.9p3/6, H.9p3/8, H.9p3/10, H.9p3/12, H.11.3p1/1, H.11.3p1/2, H.11.3p1/4, H.11.3p1/6, H.11.3p1/8, H.11.3p1/10, H.11.3p1/12, H.11.3p1/14,
H.11.3p1/16, H.11.3p1/18, H.11.3p1/20, H.11.3p1/22, H.11.3p1/24, H.11.3p1/26, H.11.3p1/28, H.11.3p1/30, H.12.1p3/1, H.12.1p3/2, H.12.1p4/1, H.12.1p4/2). -/
def Prototype.instances (profile : Profile) (own : Prototype) : List Prototype :=
  let floating := profile.floating
  let behind (c : Char) : List Char := ((own.name.toList.dropWhile (· ≠ c)).drop 1)
  let isWide (c : Char) : Bool := (behind c).head? = some 'x'
  -- What stands in front of N says which base it is for.
  let isDecimal := own.name.startsWith "d" && own.name.contains 'M' || (own.name.splitOn "dN").length = 2
  let isOfBytes := !own.type.names.any fun word => word.startsWith "_Float" || word.startsWith "_Decimal"
  let widths (c : Char) : List Nat :=
    if isWide c then (if isDecimal then floating.decimalExtended else floating.extended)
    else if isDecimal then (if floating.hasDecimal then [32, 64, 128] ++ floating.decimalInterchange else []) ++ (if isOfBytes then floating.decimalEncodings else [])
    else floating.interchange ++ (if isOfBytes then floating.encodings else [])
  let with_ (n m : Nat) : Prototype :=
    let written (text : String) : String := String.join (text.toList.map fun c => if c = 'N' then toString n else if c = 'M' then toString m else c.toString)
    -- The text gives `ilogbdN` the parameter of `ilogbdNx`. In C23 7.12.7.8p1 each of the three has one of its own type.
    let type := if own.name = "ilogbdN" then own.type.mapNames fun word => if word = "_DecimalNx" then "_DecimalN" else word else own.type
    { own with name := written own.name, type := type.mapNames written }
  if own.name.contains 'M' then
    (widths 'M').flatMap fun m => ((widths 'N').filter fun n => if isOfBytes then m ≠ n else if !isWide 'M' && isWide 'N' then m ≤ n else m < n).map (with_ · m)
  else (widths 'N').map (with_ · 0)

/-- The headers that every implementation has, a freestanding one too, each with the functions of it that there are: none where all are (C23 4p7/3 to 4p7/6). With Annex F or with decimal types there are a few more (C23 4p8/1). -/
def everywhere (profile : Profile) : List (String × Option (List String)) :=
  let isOfAnnexF := profile.floating.isIec60559 || profile.floating.hasDecimal
  let numbers := ["strtod", "strtof", "strtold", "strtod32", "strtod64", "strtod128"]
  ((["def", "int", "bit", "bool", "arg", "align", "noreturn"].map ("std" ++ ·) ++ ["limits", "float", "iso646"]).map fun own => (own ++ ".h", none))
    ++ [("string.h", some ((prototypes.filter (·.header = "string.h")).map (·.name) |>.filter fun name => !["strcoll", "strdup", "strerror", "strndup", "strtok", "strxfrm"].contains name)),
      ("stdlib.h", some ("memalignment" :: if isOfAnnexF then numbers else []))]
    ++ if isOfAnnexF then [("fenv.h", none), ("math.h", none)] else []

/-- The macros and types that Annex H adds to a header. `text` puts these and the functions of the annex, and nothing else of it, behind the one condition of C23 H.8p1/1, H.3p5/1. -/
def furtherOf (profile : Profile) (name : String) : List String :=
  let further := profile.floating.further
  match name with
  | "float.h" => furtherCharacteristics profile
  | "math.h" => furtherOfMath profile
  -- C23 H.9p3/13
  | "complex.h" => (further.filter (!·.isDecimal)).map fun type => define s!"CMPLX{type.suffix.toUpper}(x, y)" s!"(__iso_complex(({type.words})(x), ({type.words})(y)))"
  -- C23 H.13p5/4, H.13p5/5
  | "tgmath.h" => (((narrowingNames further).map (·.1)).filter fun name => !((narrowingNames []).map (·.1)).contains name).map genericMacro
  | _ => []

/-- The text of a standard header (C23 7.1.2p1/1, 7.1.2p1/2, K.3.6.4.2p8/1 to K.3.6.4.2p8/4). -/
def text (profile : Profile) (name : String) : Option String := do
  -- C23 4p7/1, 5.2.2.2p1/2
  let isWhole := profile.translation.isHosted || profile.translation.providesHeader name
  let only ← if isWhole then some none else (everywhere profile).lookup name
  let lines ← own profile name
  let holds (condition : String) : Bool := match condition with
    | "" => true
    | "__STDC_IEC_60559_BFP__" => profile.floating.isIec60559
    | "__STDC_IEC_60559_DFP__" => profile.floating.hasDecimal
    | _ => false
  /- What a prototype names that this header doesn't declare: a program that wants these names includes the header that has them, and another program can use them as its own (C23 7.1.3p1/1, 7.1.3p1/5). The types are the same by their tags. -/
  let others : List (String × String) := match name with
    | "stdio.h" => [("va_list", "struct __iso_va_list *")]
    | "wchar.h" => [("va_list", "struct __iso_va_list *"), ("FILE", "struct __iso_file")]
    | "inttypes.h" => [("wchar_t", spell profile.integers.wideCharacters)]
    | _ => []
  let before := others.filterMap fun (own, _) => if own = "va_list" then some ("struct __iso_va_list " ++ argumentsState ++ ";") else if own = "FILE" then some "struct __iso_file;" else none
  let own := prototypes.filter fun own => own.header = name && !own.isOwn && holds own.condition && only.all (·.contains own.name)
  let bounds := if !profile.library.hasBounds then []
    else
      -- `bsearch_s` itself is for an array that isn't `const` (C23 K.3.6.4.2p8); the macro is in front of it, so that its name stands in parentheses.
      boundsOf profile name ++ (prototypes.filter fun own => own.header = name && own.place.clause.startsWith "K").map fun own =>
        (own.type.mapNames fun word => if word = "QVoid" then "void" else (others.lookup word).getD word).write (if own.name = "bsearch_s" then "(bsearch_s)" else own.name) ++ ";"
  let declared (own : Prototype) : String := (own.type.mapNames fun word => (others.lookup word).getD word).write own.name ++ ";"
  let (annex, usual) := own.partition (·.place.clause.startsWith "H")
  let (asked, usual) := usual.partition fun own => own.place.clause.startsWith "F.10.13" || own.place.clause.startsWith "F.10.14"
  /- What a header brings is there once, whatever a program has done with it in between: all but <assert.h>, which looks at NDEBUG each time (C23 7.1.2p5/1, K.3.1.1p1, H.8p1). -/
  let guard := "__iso_has_" ++ (name.dropEnd 2).toString
  let once (lines : List String) : List String := if name = "assert.h" then lines else s!"#ifndef {guard}" :: define guard "1" :: lines ++ ["#endif"]
  return "\n".intercalate (checkBounded bounds ++ once (lines ++ before ++ (usual.map declared).eraseDups ++ whenAsked (asked.map declared).eraseDups ++ whenWanted (furtherOf profile name ++ (annex.flatMap (·.instances profile)).map declared) ++ whenBounded bounds)) ++ "\n"

end IsoC.Headers
