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
  | .extended isSigned number => s!"__iso_extended_{if isSigned then "s" else "u"}{number}"

/-- An integer constant expression with a value, and with the type that an object of some type has after the integer promotions (C23 5.3.5.3.2p2, 5.3.5.3.2p3). The least value of a type is none of its constants, but one more than it is, negated. -/
def constant (profile : Profile) (type : IntegerType) (n : Int) : String :=
  let type := type.promoted profile.integers
  let suffix := match type with
    | .standard isSigned .long => if isSigned then "L" else "UL"
    | .standard isSigned .longLong => if isSigned then "LL" else "ULL"
    | .standard false _ => "U"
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

def define (name value : String) : String := s!"#define {name} {value}"

/-- The macro for the version of a header (C23 7.1.2p6). -/
def version (name : String) : String := define s!"__STDC_VERSION_{name}_H__" "202311L"

def typedef (name : String) (type : IntegerType) : String := s!"typedef {spell type} {name};"

/-- C23 7.21.1p4/3 -/
def null : String := define "NULL" "((void *)0)"

def size (profile : Profile) : String := typedef "size_t" profile.integers.sizes
def wide (profile : Profile) : String := typedef "wchar_t" profile.integers.wideCharacters

/-- C23 7.2.1 -/
def assertH : List String :=
  ["#undef assert", version "ASSERT", "#ifdef NDEBUG", define "assert(...)" "((void)0)", "#else", "void __iso_assert(const char *, const char *, int, const char *);",
    define "assert(...)" "((__VA_ARGS__) ? (void)0 : __iso_assert(#__VA_ARGS__, __FILE__, __LINE__, __func__))", "#endif"]

/-- C23 7.5 -/
def errnoH (profile : Profile) : List String :=
  (profile.library.errors.map fun (name, number, _) => define name (toString number)) ++ ["extern thread_local int __iso_errno;", define "errno" "__iso_errno"]

/-- C23 7.10, 5.3.5.3.2 -/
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

/-- The characteristics of a type (C23 5.3.5.3.3p31 to 5.3.5.3.3p33): with `p` digits in the base `b`, and exponents from `least` to `greatest`. -/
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
      [define (front ++ "_DECIMAL_DIG") (toString digits), define (front ++ "_DIG") (toString kept), define (front ++ "_MIN_10_EXP") s!"({least10})", define (front ++ "_MAX_10_EXP") (toString greatest10),
        define (front ++ "_NORM_MAX") (value greatest format.greatestQuantum), define (front ++ "_HAS_SUBNORM") "1", define (front ++ "_IS_IEC_60559") "1"])

/-- A NaN and an infinity of a type as a constant expression: the operators of ours give them, and nothing else can. -/
def nanOf (suffix : String) : String := s!"(__iso_nan(0.0{suffix}))"
def signalingOf (suffix : String) : String := s!"(__iso_snan(0.0{suffix}))"
def infinityOf (suffix : String) : String := s!"(__iso_infinity(0.0{suffix}))"

/-- The name of a type of Annex H in the macros for it: `FLT32X`, `DEC96` (C23 H.3p4/3, H.3p4/4). -/
def frontOf : FloatingType → String
  | .interchange width => s!"FLT{width}"
  | .extended width => s!"FLT{width}X"
  | .decimalInterchange width => s!"DEC{width}"
  | .decimalExtended width => s!"DEC{width}X"
  | _ => ""

/-- What only a program gets that asks for Annex H before it includes the header (C23 H.8p1). -/
def whenWanted (lines : List String) : List String := if lines.isEmpty then [] else "#ifdef __STDC_WANT_IEC_60559_TYPES_EXT__" :: lines ++ ["#endif"]

/-- The characteristics of the types of Annex H, and how many digits keep a number of a format that no type has (C23 H.3p5, H.3p7). -/
def furtherCharacteristics (profile : Profile) : List String :=
  whenWanted ((profile.floating.further.flatMap fun type => define (frontOf type ++ "_SNAN") (signalingOf type.suffix) :: characteristics profile (frontOf type) type)
    ++ profile.floating.encodings.flatMap fun width => (characteristics profile s!"FLT{width}" (.interchange width)).filter fun line => (line.splitOn "_DIG ").length = 2 && (line.splitOn "MANT").length = 1)

/-- C23 7.7, 5.3.5.3.3, 5.3.5.3.4 -/
def floatH (profile : Profile) : List String :=
  let own := profile.floating
  let widest := [own.float, own.double, own.longDouble].foldl (fun most format => max most format.precision) 0
  [version "FLOAT", define "FLT_ROUNDS" "__iso_rounds()", "int __iso_rounds(void);", define "FLT_EVAL_METHOD" (toString own.evaluation), define "FLT_RADIX" (toString own.float.base),
    define "DECIMAL_DIG" (toString ((logarithm 10 (own.float.base ^ widest) 1).toNat + 2)), define "INFINITY" (infinityOf "F"), define "NAN" (nanOf "F"), define "FLT_SNAN" (signalingOf "F"),
    define "DBL_SNAN" (signalingOf ""), define "LDBL_SNAN" (signalingOf "L")]
    ++ characteristics profile "FLT" .float ++ characteristics profile "DBL" .double ++ characteristics profile "LDBL" .longDouble
    ++ (if own.hasDecimal then
      [define "DEC_EVAL_METHOD" (toString own.decimalEvaluation), define "DEC_INFINITY" (infinityOf "DF"), define "DEC_NAN" (nanOf "DF"), define "DEC32_SNAN" (signalingOf "DF"), define "DEC64_SNAN" (signalingOf "DD"),
        define "DEC128_SNAN" (signalingOf "DL")]
        ++ characteristics profile "DEC32" .decimal32 ++ characteristics profile "DEC64" .decimal64 ++ characteristics profile "DEC128" .decimal128
      else [])
    ++ furtherCharacteristics profile

/-- C23 7.9 -/
def iso646H : List String :=
  [("and", "&&"), ("or", "||"), ("not", "!"), ("bitand", "&"), ("bitor", "|"), ("xor", "^"), ("compl", "~"), ("and_eq", "&="), ("or_eq", "|="), ("xor_eq", "^="), ("not_eq", "!=")].map fun (name, value) => define name value

/-- C23 7.21 -/
def stddefH (profile : Profile) : List String :=
  [version "STDDEF", null, size profile, wide profile, typedef "ptrdiff_t" profile.integers.differences, "typedef typeof_unqual(nullptr) nullptr_t;",
    s!"typedef struct __iso_max_align \{ alignas({profile.storage.greatestAlignment}) long long __iso_a; long double __iso_b; } max_align_t;", define "unreachable()" "(__iso_unreachable())",
    define "offsetof(type, member)" "(__iso_offsetof(((type *)0)->member))"]

/-- The integer types of an implementation that isn't bit-precise, by their widths, the first one of each (C23 7.22.2.2p3, 7.22.1p4/4). -/
def ofWidth (profile : Profile) (isSigned : Bool) (width : Nat) : Option IntegerType :=
  [Standard.signedChar, .short, .int, .long, .longLong].map (IntegerType.standard isSigned) |>.find? fun type => profile.integers.width type = width

/-- C23 7.22.2, 7.22.3, 7.22.4, 7.22.5 and 7.22.6: the types by their widths, what they can have, and constants of them. -/
def stdintH (profile : Profile) : List String :=
  let own := profile.integers
  let limits (front : String) (type : IntegerType) : List String :=
    [define (front ++ "_WIDTH") (toString (own.width type)), define (front ++ "_MAX") (constant profile type (own.greatestOf type))]
      ++ (if own.isSigned type then [define (front ++ "_MIN") (constant profile type (own.least type))] else [])
  let widths := [8, 16, 32, 64]
  let pairs := widths.flatMap fun width =>
    match ofWidth profile true width, ofWidth profile false width with
    | some signed, some unsigned =>
      let fast := if width = 8 then signed else profile.library.fast.getD signed
      let fast := if own.width fast < width then signed else fast
      let suffix (type : IntegerType) : String := ((constant profile type 1).drop 1).toString
      [typedef s!"int{width}_t" signed, typedef s!"uint{width}_t" unsigned, typedef s!"int_least{width}_t" signed, typedef s!"uint_least{width}_t" unsigned, typedef s!"int_fast{width}_t" fast,
        typedef s!"uint_fast{width}_t" fast.toUnsigned]
        ++ limits s!"INT{width}" signed ++ limits s!"UINT{width}" unsigned ++ limits s!"INT_LEAST{width}" signed ++ limits s!"UINT_LEAST{width}" unsigned ++ limits s!"INT_FAST{width}" fast
        ++ limits s!"UINT_FAST{width}" fast.toUnsigned
        ++ [define s!"INT{width}_C(value)" (let own := suffix signed; if own = "" then "value" else "value##" ++ own), define s!"UINT{width}_C(value)" (let own := suffix unsigned; if own = "" then "value" else "value##" ++ own)]
    | _, _ => []
  let suffix (type : IntegerType) : String := ((constant profile type 1).drop 1).toString
  [version "STDINT"] ++ pairs
    ++ [typedef "intptr_t" own.addresses, typedef "uintptr_t" own.addresses.toUnsigned, typedef "intmax_t" own.greatest, typedef "uintmax_t" own.greatest.toUnsigned]
    ++ limits "INTPTR" own.addresses ++ limits "UINTPTR" own.addresses.toUnsigned ++ limits "INTMAX" own.greatest ++ limits "UINTMAX" own.greatest.toUnsigned
    ++ limits "PTRDIFF" own.differences ++ limits "SIG_ATOMIC" .int ++ limits "SIZE" own.sizes ++ limits "WCHAR" own.wideCharacters ++ limits "WINT" own.wideOrEnd
    ++ [define "INTMAX_C(value)" ("value##" ++ suffix own.greatest), define "UINTMAX_C(value)" ("value##" ++ suffix own.greatest.toUnsigned)]

/-- The length modifier for an integer type in a format (C23 7.23.6.2p7). -/
def modifier : IntegerType → String
  | .standard _ .signedChar => "hh"
  | .standard _ .short => "h"
  | .standard _ .long => "l"
  | .standard _ .longLong => "ll"
  | _ => ""

/-- C23 7.8 -/
def inttypesH (profile : Profile) : List String :=
  let own := profile.integers
  let all (name : String) (type : IntegerType) : List String :=
    (["d", "i", "b", "B", "o", "u", "x", "X"].map fun letter => define ("PRI" ++ letter ++ name) ("\"" ++ modifier type ++ letter ++ "\""))
      ++ (["d", "i", "b", "o", "u", "x"].map fun letter => define ("SCN" ++ letter ++ name) ("\"" ++ modifier type ++ letter ++ "\""))
  let widths := [8, 16, 32, 64].flatMap fun width =>
    match ofWidth profile true width with
    | some type =>
      let fast := if width = 8 then type else profile.library.fast.getD type
      let fast := if own.width fast < width then type else fast
      all (toString width) type ++ all s!"LEAST{width}" type ++ all s!"FAST{width}" fast
    | none => []
  ["#include <stdint.h>", version "INTTYPES", wide profile, "typedef struct __iso_imaxdiv { intmax_t quot; intmax_t rem; } imaxdiv_t;"] ++ widths ++ all "MAX" own.greatest ++ all "PTR" own.addresses

/-- C23 7.11.1: the members that `localeconv` fills. -/
def localeH : List String :=
  [null, define "LC_ALL" "6", define "LC_COLLATE" "3", define "LC_CTYPE" "0", define "LC_MONETARY" "4", define "LC_NUMERIC" "1", define "LC_TIME" "2",
    "struct lconv { char *decimal_point, *thousands_sep, *grouping, *int_curr_symbol, *currency_symbol, *mon_decimal_point, *mon_thousands_sep, *mon_grouping, *positive_sign, *negative_sign; "
      ++ "char int_frac_digits, frac_digits, p_cs_precedes, p_sep_by_space, n_cs_precedes, n_sep_by_space, p_sign_posn, n_sign_posn, int_p_cs_precedes, int_p_sep_by_space, int_n_cs_precedes, int_n_sep_by_space, int_p_sign_posn, "
      ++ "int_n_sign_posn; };"]

/-- C23 7.13.1. The object has the number of what `setjmp` has saved. -/
def setjmpH : List String :=
  [version "SETJMP", "typedef struct __iso_jump { unsigned long __iso_number; unsigned long __iso_rest[24]; } jmp_buf[1];", "int __iso_setjmp(jmp_buf);", define "setjmp(env)" "__iso_setjmp(env)"]

/-- C23 7.14.1p3 -/
def signalH (profile : Profile) : List String :=
  ["typedef int sig_atomic_t;", define "SIG_DFL" "((void (*)(int))0)", define "SIG_IGN" "((void (*)(int))1)", define "SIG_ERR" "((void (*)(int))-1)"] ++ profile.library.signals.map fun (name, number) => define name (toString number)

/-- C23 7.16.1 -/
def stdargH : List String :=
  [version "STDARG", "typedef struct __iso_va_list { unsigned long __iso_call; unsigned long __iso_next; unsigned long __iso_rest; } va_list[1];", "void __iso_va_start(va_list);", "void *__iso_va_arg(va_list, ...);",
    "void __iso_va_copy(va_list, va_list);", "void __iso_va_end(va_list);", define "va_start(ap, ...)" "__iso_va_start(ap)", define "va_arg(ap, type)" "(*(type *)__iso_va_arg(ap, (type *)0))",
    define "va_copy(dest, src)" "__iso_va_copy(dest, src)", define "va_end(ap)" "__iso_va_end(ap)"]

/-- A generic function of C23 7.18 for its argument: one for each width of the standard types, which a bit-precise type with the same width has, too. -/
def ofBits (profile : Profile) (name : String) (isSameType : Bool) : String :=
  let widths := [("uc", "unsigned char", IntegerType.unsignedChar), ("us", "unsigned short", .unsignedShort), ("ui", "unsigned int", .unsignedInt), ("ul", "unsigned long", .unsignedLong), ("ull", "unsigned long long", .unsignedLongLong)]
  let arm (type suffix : String) : String := s!"{type}: {if isSameType then s!"({type})" else ""}{name}_{suffix}(value)"
  let standard := widths.map fun (suffix, type, _) => arm type suffix
  let precise := (widths.foldl (fun (found : List (Nat × String)) (suffix, _, type) =>
    let width := profile.integers.width type
    if found.any (·.1 = width) then found else found ++ [(width, suffix)]) []).map fun (width, suffix) => arm s!"unsigned _BitInt({width})" suffix
  define (name ++ "(value)") ("(_Generic((value), " ++ ", ".intercalate (standard ++ precise) ++ "))")

/-- C23 7.18.1, 7.18.2 -/
def stdbitH (profile : Profile) : List String :=
  ["#include <stdint.h>", version "STDBIT", size profile, define "__STDC_ENDIAN_LITTLE__" "1234", define "__STDC_ENDIAN_BIG__" "4321",
    define "__STDC_ENDIAN_NATIVE__" (if profile.storage.isLittleEndian then "__STDC_ENDIAN_LITTLE__" else "__STDC_ENDIAN_BIG__")]
    ++ (["stdc_leading_zeros", "stdc_leading_ones", "stdc_trailing_zeros", "stdc_trailing_ones", "stdc_first_leading_zero", "stdc_first_leading_one", "stdc_first_trailing_zero", "stdc_first_trailing_one", "stdc_count_zeros",
      "stdc_count_ones", "stdc_has_single_bit", "stdc_bit_width"].map fun name => ofBits profile name false)
    ++ (["stdc_bit_floor", "stdc_bit_ceil"].map fun name => ofBits profile name true)

/-- C23 7.20. What the operands and the result are is known by their types. -/
def stdckdintH : List String :=
  [version "STDCKDINT", "_Bool __iso_ckd(int, ...);", define "ckd_add(result, a, b)" "((_Bool)__iso_ckd(0, (result), (a), (b)))", define "ckd_sub(result, a, b)" "((_Bool)__iso_ckd(1, (result), (a), (b)))",
    define "ckd_mul(result, a, b)" "((_Bool)__iso_ckd(2, (result), (a), (b)))"]

/-- A pointer that a generic search function returns: to something `const` where its array is (C23 7.26.5.1p1). `call` has the array as `s`. -/
def sameQualification (name parameters call void : String) : String :=
  define s!"{name}({parameters})" s!"(_Generic(1 ? (s) : (void *)1, const void *: (const {void} *){name}({call}), default: {name}({call})))"

/-- C23 7.26.1, 7.26.5.1 -/
def stringH (profile : Profile) : List String :=
  [version "STRING", null, size profile, "void *memchr(const void *, int, size_t);", "char *strchr(const char *, int);", "char *strpbrk(const char *, const char *);", "char *strrchr(const char *, int);",
    "char *strstr(const char *, const char *);", sameQualification "memchr" "s, c, n" "(s), (c), (n)" "void", sameQualification "strchr" "s, c" "(s), (c)" "char", sameQualification "strpbrk" "s, t" "(s), (t)" "char",
    sameQualification "strrchr" "s, c" "(s), (c)" "char", sameQualification "strstr" "s, t" "(s), (t)" "char"]

/-- C23 7.24.1, 7.24.6.2p5 -/
def stdlibH (profile : Profile) : List String :=
  [version "STDLIB", null, size profile, wide profile, "typedef struct __iso_div { int quot; int rem; } div_t;", "typedef struct __iso_ldiv { long quot; long rem; } ldiv_t;",
    "typedef struct __iso_lldiv { long long quot; long long rem; } lldiv_t;", "typedef struct __iso_once { int __iso_state; } once_flag;", define "ONCE_FLAG_INIT" "{ 0 }", define "EXIT_FAILURE" "1", define "EXIT_SUCCESS" "0",
    define "RAND_MAX" (toString profile.library.greatestRandom), "size_t __iso_mb_cur_max(void);", define "MB_CUR_MAX" "(__iso_mb_cur_max())", "void call_once(once_flag *, void (*)(void));",
    "void *bsearch(const void *, const void *, size_t, size_t, int (*)(const void *, const void *));",
    define "bsearch(key, s, count, size, compare)" "(_Generic(1 ? (s) : (void *)1, const void *: (const void *)bsearch((key), (s), (count), (size), (compare)), default: bsearch((key), (s), (count), (size), (compare))))"]

/-- C23 7.23.1 -/
def stdioH (profile : Profile) : List String :=
  [version "STDIO", null, size profile, "typedef struct __iso_file { unsigned long __iso_number; unsigned long __iso_rest[26]; } FILE;", "#include <stdarg.h>",
    "typedef struct __iso_position { long __iso_place; unsigned __iso_shift[2]; } fpos_t;", "extern FILE __iso_streams[3];", define "stdin" "(&__iso_streams[0])", define "stdout" "(&__iso_streams[1])",
    define "stderr" "(&__iso_streams[2])", define "_IOFBF" "0", define "_IOLBF" "1", define "_IONBF" "2", define "BUFSIZ" "8192", define "EOF" "(-1)", define "FOPEN_MAX" "16", define "FILENAME_MAX" "4096",
    define "L_tmpnam" "20", define "TMP_MAX" "238328", define "SEEK_SET" "0", define "SEEK_CUR" "1", define "SEEK_END" "2", define "_PRINTF_NAN_LEN_MAX" "4"]

/-- C23 7.29.1 -/
def timeH (profile : Profile) : List String :=
  [version "TIME", null, size profile, typedef "clock_t" .long, typedef "time_t" .long, "struct timespec { time_t tv_sec; long tv_nsec; };",
    "struct tm { int tm_sec, tm_min, tm_hour, tm_mday, tm_mon, tm_year, tm_wday, tm_yday, tm_isdst; };", define "CLOCKS_PER_SEC" s!"((clock_t){profile.library.clocksPerSecond})"] ++ profile.library.timeBases.map fun (name, number, _) => define name (toString number)

def multibyteState : String := "typedef struct __iso_shift { int __iso_count; unsigned __iso_value; } mbstate_t;"

/-- C23 7.30.1 -/
def ucharH (profile : Profile) : List String :=
  [version "UCHAR", size profile, multibyteState, typedef "char8_t" .unsignedChar, typedef "char16_t" profile.integers.characters16, typedef "char32_t" profile.integers.characters32]

/-- C23 7.31.1, 7.31.4.6.1 -/
def wcharH (profile : Profile) : List String :=
  let own := profile.integers
  [version "WCHAR", null, size profile, wide profile, multibyteState, typedef "wint_t" own.wideOrEnd, "struct tm;", "#include <stdio.h>", define "WEOF" "((wint_t)-1)",
    define "WCHAR_WIDTH" (toString (own.width own.wideCharacters)), define "WCHAR_MAX" (constant profile own.wideCharacters (own.greatestOf own.wideCharacters)),
    define "WCHAR_MIN" (constant profile own.wideCharacters (own.least own.wideCharacters)), "wchar_t *wcschr(const wchar_t *, wchar_t);", "wchar_t *wcspbrk(const wchar_t *, const wchar_t *);",
    "wchar_t *wcsrchr(const wchar_t *, wchar_t);", "wchar_t *wcsstr(const wchar_t *, const wchar_t *);", "wchar_t *wmemchr(const wchar_t *, wchar_t, size_t);", sameQualification "wcschr" "s, c" "(s), (c)" "wchar_t",
    sameQualification "wcspbrk" "s, t" "(s), (t)" "wchar_t", sameQualification "wcsrchr" "s, c" "(s), (c)" "wchar_t", sameQualification "wcsstr" "s, t" "(s), (t)" "wchar_t",
    sameQualification "wmemchr" "s, c, n" "(s), (c), (n)" "wchar_t"]

/-- C23 7.32.1 -/
def wctypeH (profile : Profile) : List String :=
  [version "WCTYPE", typedef "wint_t" profile.integers.wideOrEnd, "typedef unsigned long wctype_t;", "typedef const int *wctrans_t;", define "WEOF" "((wint_t)-1)"]

/-- C23 7.6.1. The flags are those of the architecture, and so are the directions of rounding. -/
def fenvH (profile : Profile) : List String :=
  [version "FENV", "typedef struct __iso_environment { unsigned __iso_flags, __iso_rounding, __iso_decimal, __iso_rest[5]; } fenv_t;", "typedef struct __iso_modes { unsigned __iso_rounding, __iso_decimal; } femode_t;",
    "typedef unsigned short fexcept_t;", define "FE_INVALID" "1", define "FE_DIVBYZERO" "4", define "FE_OVERFLOW" "8", define "FE_UNDERFLOW" "16", define "FE_INEXACT" "32", define "FE_ALL_EXCEPT" "61",
    define "FE_TONEAREST" "0", define "FE_DOWNWARD" "1024", define "FE_UPWARD" "2048", define "FE_TOWARDZERO" "3072", define "FE_DFL_ENV" "((const fenv_t *)-1)", define "FE_DFL_MODE" "((const femode_t *)-1)"]
    ++ (if profile.floating.hasDecimal then
      [define "FE_DEC_TONEAREST" "0", define "FE_DEC_TOWARDZERO" "1", define "FE_DEC_UPWARD" "2", define "FE_DEC_DOWNWARD" "3", define "FE_DEC_TONEARESTFROMZERO" "4"] else [])

/-- A classification or a comparison for the type of its arguments after the usual arithmetic conversions, the value in that type (C23 7.12.4.2p2/2, 7.12.18.1p1). -/
def ofRealTypes (profile : Profile) (name : String) (count : Nat) : String :=
  let names := ["x", "y"].take count
  let own := profile.floating
  -- C23 H.11.1p2/1
  let types := [("float", "f"), ("double", ""), ("long double", "l")] ++ (if own.hasDecimal then [("_Decimal32", "d32"), ("_Decimal64", "d64"), ("_Decimal128", "d128")] else [])
    ++ own.further.map fun type => (type.words, suffixOf type)
  let test := " + ".intercalate (names.map fun name => s!"({name})")
  define s!"{name}({", ".intercalate names})" (s!"(_Generic({test}, " ++ ", ".intercalate (types.map fun (type, suffix) => s!"{type}: __iso_{name}{suffix}") ++ s!")({", ".intercalate (names.map fun name => s!"({name})")}))")

/-- The prototypes of these. -/
def realPrototypes (profile : Profile) (name : String) (count : Nat) : List String :=
  let types := [("float", "f"), ("double", ""), ("long double", "l")] ++ (if profile.floating.hasDecimal then [("_Decimal32", "d32"), ("_Decimal64", "d64"), ("_Decimal128", "d128")] else [])
    ++ profile.floating.further.map fun type => (type.words, suffixOf type)
  types.map fun (type, suffix) => s!"int __iso_{name}{suffix}({", ".intercalate (List.replicate count type)});"

def classifications : List String := ["fpclassify", "iscanonical", "isfinite", "isinf", "isnan", "isnormal", "signbit", "issignaling", "issubnormal", "iszero"]
def comparisons : List String := ["isgreater", "isgreaterequal", "isless", "islessequal", "islessgreater", "isunordered", "iseqsig"]

/-- The types in which operations of a type are done, and the infinities of Annex H (C23 H.11.1p6, H.11.1p7, H.11.2p2). -/
def furtherOfMath (profile : Profile) : List String :=
  let own := profile.floating
  let of (type : FloatingType) : String :=
    let method := if type.isDecimal then own.decimalEvaluation else own.evaluation
    let wider : List (Int × FloatingType) := if type.isDecimal then [(1, .decimal64), (2, .decimal128)] else [(0, .float), (1, .double), (2, .longDouble)]
    match wider.lookup method with
    | some other => if (profile.format type).isWithin (profile.format other) && !(profile.format other).isWithin (profile.format type) then other.words else type.words
    | none => type.words
  let interchange := own.further.filter fun type => match type with | .interchange _ | .decimalInterchange _ => true | _ => false
  whenWanted (s!"typedef {of .longDouble} long_double_t;" :: (interchange.map fun type => s!"typedef {of type} {type.words}_t;")
    ++ own.further.map fun type => define ("HUGE_VAL_" ++ type.suffix.toUpper) (infinityOf type.suffix))

/-- C23 7.12.1 -/
def mathH (profile : Profile) : List String :=
  let own := profile.floating
  let wider (method : Int) (name : String) (standing : Int) : String := if method = 2 then "long double" else if standing ≤ method then "double" else name
  [version "MATH", s!"typedef {wider own.evaluation "float" 1} float_t;", s!"typedef {wider own.evaluation "double" 3} double_t;", define "HUGE_VAL" (infinityOf ""), define "HUGE_VALF" (infinityOf "F"), define "HUGE_VALL" (infinityOf "L"),
    define "INFINITY" (infinityOf "F"), define "NAN" (nanOf "F"), define "FP_NAN" "0", define "FP_INFINITE" "1", define "FP_ZERO" "2", define "FP_SUBNORMAL" "3", define "FP_NORMAL" "4", define "FP_INT_UPWARD" "0",
    define "FP_INT_DOWNWARD" "1", define "FP_INT_TOWARDZERO" "2", define "FP_INT_TONEARESTFROMZERO" "3", define "FP_INT_TONEAREST" "4", define "FP_ILOGB0" "(-2147483647 - 1)", define "FP_ILOGBNAN" "(-2147483647 - 1)",
    define "FP_LLOGB0" (constant profile .long (profile.integers.least .long)), define "FP_LLOGBNAN" (constant profile .long (profile.integers.least .long)), define "MATH_ERRNO" "1", define "MATH_ERREXCEPT" "2",
    define "math_errhandling" (toString ((if profile.library.mathSetsErrno then 1 else 0) + (if profile.library.mathRaises then 2 else 0)))]
    ++ (if own.hasDecimal then
      ["typedef _Decimal32 _Decimal32_t;", "typedef _Decimal64 _Decimal64_t;", define "HUGE_VAL_D32" (infinityOf "DF"), define "HUGE_VAL_D64" (infinityOf "DD"), define "HUGE_VAL_D128" (infinityOf "DL"),
        define "DEC_INFINITY" (infinityOf "DF"), define "DEC_NAN" (nanOf "DF")] else [])
    ++ furtherOfMath profile ++ (classifications.flatMap fun name => ofRealTypes profile name 1 :: realPrototypes profile name 1) ++ (comparisons.flatMap fun name => ofRealTypes profile name 2 :: realPrototypes profile name 2)

/-- C23 7.3.1 -/
def complexH (profile : Profile) : List String :=
  [version "COMPLEX", define "complex" "_Complex", define "_Complex_I" "(__iso_complex(0.0F, 1.0F))",
    -- C23 7.3.1p7/3, G.6.1p1/8
    define "I" (if profile.floating.hasImaginary then "_Imaginary_I" else "_Complex_I"), define "CMPLX(x, y)" "(__iso_complex((double)(x), (double)(y)))",
    define "CMPLXF(x, y)" "(__iso_complex((float)(x), (float)(y)))", define "CMPLXL(x, y)" "(__iso_complex((long double)(x), (long double)(y)))"]
    -- C23 H.9p3/13
    ++ whenWanted ((profile.floating.further.filter (!·.isDecimal)).map fun type => define s!"CMPLX{type.suffix.toUpper}(x, y)" s!"(__iso_complex(({type.words})(x), ({type.words})(y)))")
    ++ (if profile.floating.hasImaginary then [define "imaginary" "_Imaginary", define "_Imaginary_I" "(__iso_imaginary(1.0F))"] else [])

/-- C23 7.28.1 -/
def threadsH : List String :=
  [version "THREADS", "#include <time.h>", "typedef struct __iso_condition { unsigned long __iso_number; unsigned long __iso_rest[5]; } cnd_t;", "typedef unsigned long thrd_t;", "typedef unsigned tss_t;",
    "typedef struct __iso_mutex { unsigned long __iso_number; unsigned long __iso_rest[4]; } mtx_t;", "typedef void (*tss_dtor_t)(void *);", "typedef int (*thrd_start_t)(void *);",
    "typedef struct __iso_once { int __iso_state; } once_flag;", define "ONCE_FLAG_INIT" "{ 0 }", define "TSS_DTOR_ITERATIONS" "4", "enum { mtx_plain = 0, mtx_recursive = 1, mtx_timed = 2 };",
    "enum { thrd_success = 0, thrd_busy = 1, thrd_error = 2, thrd_nomem = 3, thrd_timedout = 4 };",
    -- <stdlib.h> has it, too (C23 7.24.1p5).
    "void call_once(once_flag *, void (*)(void));"]

/-- The names of the atomic types, and the direct types (C23 7.17.6p1, Table 7.6). -/
def atomicTypes : List (String × String) :=
  [("bool", "bool"), ("char", "char"), ("schar", "signed char"), ("uchar", "unsigned char"), ("short", "short"), ("ushort", "unsigned short"), ("int", "int"), ("uint", "unsigned int"), ("long", "long"), ("ulong", "unsigned long"),
    ("llong", "long long"), ("ullong", "unsigned long long"), ("char8_t", "__iso_char8"), ("char16_t", "__iso_char16"), ("char32_t", "__iso_char32"), ("wchar_t", "__iso_wide")]
  ++ (["int_least", "uint_least", "int_fast", "uint_fast"].flatMap fun front => [8, 16, 32, 64].map fun width => (s!"{front}{width}_t", s!"{front}{width}_t"))
  ++ ["intptr_t", "uintptr_t", "size_t", "ptrdiff_t", "intmax_t", "uintmax_t"].map fun name => (name, name)

/-- C23 7.17.1. What a generic function does is known by the type of the object, so that the translation has it (C23 7.17.1p7/1); without an order it has that of `memory_order_seq_cst` (C23 7.17.1p6/6). -/
def stdatomicH (profile : Profile) : List String :=
  let own := profile.integers
  let locks : List (String × IntegerType) :=
    [("BOOL", .bool), ("CHAR", .char), ("CHAR8_T", .unsignedChar), ("CHAR16_T", own.characters16), ("CHAR32_T", own.characters32), ("WCHAR_T", own.wideCharacters), ("SHORT", .short), ("INT", .int), ("LONG", .long), ("LLONG", .longLong)]
  let both (name parameters call : String) : List String :=
    [define s!"{name}({parameters})" s!"__iso_{name}({call}, memory_order_seq_cst)", define s!"{name}_explicit({parameters}, order)" s!"__iso_{name}({call}, (order))"]
  [version "STDATOMIC", "#include <stdint.h>", size profile, typedef "__iso_char8" .unsignedChar, typedef "__iso_char16" own.characters16, typedef "__iso_char32" own.characters32, typedef "__iso_wide" own.wideCharacters,
    typedef "ptrdiff_t" own.differences,
    "typedef enum memory_order { memory_order_relaxed = 0, memory_order_consume = 1, memory_order_acquire = 2, memory_order_release = 3, memory_order_acq_rel = 4, memory_order_seq_cst = 5 } memory_order;",
    "typedef struct __iso_flag { _Atomic(bool) __iso_set; } atomic_flag;", define "ATOMIC_FLAG_INIT" "{ 0 }"]
    ++ (locks.map fun (name, type) => define s!"ATOMIC_{name}_LOCK_FREE" (toString (profile.storage.lockFree (integerExtent profile type).size)))
    ++ [define "ATOMIC_POINTER_LOCK_FREE" (toString (profile.storage.lockFree profile.storage.pointer.1))]
    ++ (atomicTypes.map fun (name, direct) => s!"typedef _Atomic({direct}) atomic_{name};")
    ++ [define "kill_dependency(y)" "__iso_kill_dependency(y)", define "atomic_init(obj, value)" "__iso_atomic_init((obj), (value))", define "atomic_is_lock_free(obj)" "__iso_atomic_is_lock_free(obj)"]
    ++ both "atomic_store" "object, desired" "(object), (desired)" ++ both "atomic_load" "object" "(object)" ++ both "atomic_exchange" "object, desired" "(object), (desired)"
    ++ (["strong", "weak"].flatMap fun kind =>
      let name := s!"atomic_compare_exchange_{kind}"
      [define s!"{name}(object, expected, desired)" s!"__iso_{name}((object), (expected), (desired), memory_order_seq_cst, memory_order_seq_cst)",
        define s!"{name}_explicit(object, expected, desired, success, failure)" s!"__iso_{name}((object), (expected), (desired), (success), (failure))"])
    ++ ["add", "sub", "or", "xor", "and"].flatMap fun key => both s!"atomic_fetch_{key}" "object, operand" "(object), (operand)"

/-- C23 7.25 -/
def stdnoreturnH : List String := [define "noreturn" "_Noreturn"]

/-- C23 7.19 -/
def stdboolH : List String := [define "__bool_true_false_are_defined" "1"]

/-- C23 7.27: a macro for each name, which the translation knows by the types of its arguments. -/
def tgmathH (profile : Profile) : List String :=
  let macros (names : List String) : List String := names.map fun name => define s!"{name}(...)" s!"__iso_tg_{name}(__VA_ARGS__)"
  let narrowing (further : List FloatingType) : List String := (narrowingNames further).map (·.1)
  ["#include <math.h>", "#include <complex.h>", version "TGMATH"] ++ macros (typeGeneric ++ narrowing [])
    -- C23 H.13p5/4, H.13p5/5
    ++ whenWanted (macros ((narrowing profile.floating.further).filter fun name => !(narrowing []).contains name))

/-- What the headers have for Annex K when a program asks for it (C23 K.3.2 to K.3.9), beside the functions. -/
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

/-- Something for a program that has defined `__STDC_WANT_LIB_EXT1__` as 1, and nothing for any other one (C23 K.3.1.1p1 to K.3.1.1p3). All headers have to find the same there (C23 K.3.1.1p4). -/
def whenBounded (lines : List String) : List String :=
  if lines.isEmpty then []
  else
    let asked (defined with_ without : List String) : List String := ["#ifdef __STDC_WANT_LIB_EXT1__", "#if __STDC_WANT_LIB_EXT1__"] ++ defined ++ ["#else"] ++ with_ ++ ["#endif", "#else"] ++ without ++ ["#endif"]
    let differs (number : Nat) : List String := [s!"#if __iso_ext1 != {number}", "#error __STDC_WANT_LIB_EXT1__ was defined in another way for a header before", "#endif"]
    ["#ifndef __iso_ext1"] ++ asked [define "__iso_ext1" "1"] [define "__iso_ext1" "0"] [define "__iso_ext1" "2"] ++ ["#else"] ++ asked (differs 1) (differs 0) (differs 2) ++ ["#endif", "#if __iso_ext1 == 1"] ++ lines ++ ["#endif"]

/-- What a header has of its own, beside the functions of the text. None for a name that is no standard header (C23 7.1.2p3). -/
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
  | "tgmath.h" => some (tgmathH profile)
  | "threads.h" => if profile.translation.hasThreads then some threadsH else none
  | "time.h" => some (timeH profile)
  | "uchar.h" => some (ucharH profile)
  | "wchar.h" => some (wcharH profile)
  | "wctype.h" => some (wctypeH profile)
  | _ => none

/-- Names in the text that stand for several types: what has one is no function, and our own lines have it. -/
def placeholders : List String := ["scalar", "real_floating", "type", "type1", "generic_value_type", "A", "C", "M", "QVoid", "QChar", "QWchar_t"]

mutual

def Spelled.names : Spelled → List String
  | .name words => [words]
  | .qualified _ of => of.names
  | .pointer to => to.names
  | .array of => of.names
  | .function result parameters _ => result.names ++ Spelled.namesOfAll parameters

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

def Spelled.mapAll (change : String → String) : List Spelled → List Spelled
  | [] => []
  | first :: rest => first.mapNames change :: Spelled.mapAll change rest

end

/-- Whether a header declares this function itself. What stands in Annex K is only there where a program asks for it (C23 K.3.1.1p1). -/
def Prototype.isOwn (own : Prototype) : Bool :=
  (own.type.names.any placeholders.contains) || ["va_start", "va_end", "va_copy", "va_arg", "setjmp", "unreachable", "call_once"].contains own.name || own.name.startsWith "CMPLX" || own.place.clause.startsWith "K"

/-- The functions that one of Annex H stands for: with each width that there is for N, and for M where its name has that, too (C23 H.11.1p5, H.11.4.3.1p1, H.12.4.1p1, H.12.5.1p1). Of two widths the first one is that of the result, which is the narrower one. -/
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

/-- The text of a standard header (C23 7.1.2p1). -/
def text (profile : Profile) (name : String) : Option String := do
  let lines ← own profile name
  let holds (condition : String) : Bool := match condition with
    | "" => true
    | "__STDC_IEC_60559_DFP__" => profile.floating.hasDecimal
    | "__STDC_IEC_60559_TYPES__" => !profile.floating.interchange.isEmpty
    | _ => false
  let own := prototypes.filter fun own => own.header = name && !own.isOwn && holds own.condition
  let bounds := if !profile.library.hasBounds then []
    else
      -- `bsearch_s` itself is for an array that isn't `const` (C23 K.3.6.4.2p8); the macro is in front of it, so that its name stands in parentheses.
      boundsOf profile name ++ (prototypes.filter fun own => own.header = name && own.place.clause.startsWith "K").map fun own =>
        (own.type.mapNames fun word => if word = "QVoid" then "void" else word).write (if own.name = "bsearch_s" then "(bsearch_s)" else own.name) ++ ";"
  let declared (own : Prototype) : String := own.type.write own.name ++ ";"
  let (annex, usual) := own.partition (·.place.clause.startsWith "H")
  return "\n".intercalate (lines ++ (usual.map declared).eraseDups ++ whenWanted ((annex.flatMap (·.instances profile)).map declared) ++ whenBounded bounds) ++ "\n"

end IsoC.Headers
