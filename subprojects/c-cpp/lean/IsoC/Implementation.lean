import IsoC.Floating.Number
import IsoC.Locale
import IsoC.Types


/-!
# What an implementation chooses

Everything that C23 calls implementation-defined, as fields: Annex J.3 has the list, and each field says which paragraph leaves it open. What a program means is a function of a profile and never asks it
for anything that isn't here. What the text leaves unspecified is no part of it, since nobody has to say how that comes out (C23 3.22p1); nor is what nobody defines at all.

`IsoC.Profile.Gnu` has the values of GCC and of Clang.
-/

namespace IsoC

/-- Characters, and what stands for them in a program (C23 J.3.3, J.3.4, J.3.5). -/
structure CharacterProfile where
  /-- The characters that the bytes of a source file are, where they are any (C23 5.2.1.2p1/2, 5.3.2p2/3). -/
  ofSource : List UInt8 → Option (List Char)
  /-- The edition of Unicode that says which characters an identifier can have (C23 6.4.3.1p2/1, 6.4.3.1p2/2). -/
  unicode : Unicode.Database := Unicode.reference
  /-- Whether an identifier can have a `$` (C23 6.4.3.1p2/4). -/
  hasDollar : Bool := true
  /-- How many characters of an identifier count, for a name with external linkage and for every other one; none where all do (C23 6.4.3.1p13/2). -/
  significant : Option Nat × Option Nat := (none, none)
  /-- The literal encoding: the bytes of a character in a string literal (C23 6.2.9p1/1, 6.4.5.5p2/4). -/
  literal : Char → List UInt8
  /-- The wide literal encoding (C23 6.2.9p2/1). -/
  wide : Char → List Nat
  /-- What `\a`, `\b`, `\f`, `\n`, `\r`, `\t` and `\v` are, in this order (C23 5.3.3p3/1). -/
  alphabeticEscapes : List Nat := [7, 8, 12, 10, 13, 9, 11]
  /-- The value of a character constant with more than one character, or with one that isn't a single value of the encoding (C23 6.4.5.5p11/3). -/
  several : List Nat → Int
  /-- The same for a wide one (C23 6.4.5.5p15/3). -/
  severalWide : List Nat → Nat
  /-- The greatest number of bytes of a multibyte character in any locale (C23 5.3.5.3.2p1/24). -/
  longest : Nat := 16
  /-- Whether white space that isn't the end of a line stays as it is when a file is taken apart (C23 5.2.1.2p1/10). -/
  keepsWhiteSpace : Bool := false

/-- The integers (C23 J.3.5, J.3.6, 5.3.5.3.2). -/
structure IntegerProfile where
  /-- The number of bits in a byte (C23 3.7p1). -/
  byteBits : Nat := 8
  /-- The widths of `short`, `int`, `long` and `long long`, in bits. Those of the character types are that of a byte (C23 5.3.5.3.2p1/7). -/
  widths : Nat × Nat × Nat × Nat := (16, 32, 64, 64)
  /-- Whether `char` behaves as `signed char` (C23 6.2.5p20/2). -/
  isCharSigned : Bool := true
  /-- The widths of the extended integer types (C23 6.2.5p6/1). -/
  extended : List Nat := []
  /-- Whether an extended integer type has a higher rank than a bit-precise one of the same width (C23 6.3.2.1p1/8). Of two extended ones with the same width the one that stands later in the list has the higher rank
  (C23 6.3.2.1p1/12). -/
  isExtendedHigher : Bool := true
  /-- The greatest N of `_BitInt(N)` (C23 5.3.5.3.2p1/22). -/
  mostBits : Nat
  /-- What an integer is in a signed type of this width that can't represent it; none where a signal is raised (C23 6.3.2.3p3/1). -/
  overflowed : (width : Nat) → Int → Option Int
  /-- What a negative number becomes that is shifted to the right (C23 6.5.8p5/3). -/
  shiftedRight : Int → (by_ : Nat) → Int
  /-- The type that an enumeration without a fixed one is compatible with, by the values of its constants (C23 6.7.3.3p13). -/
  ofEnumeration : List Int → IntegerType
  /-- How many bytes a bit-precise type takes, and how it is aligned (C23 6.2.6.1p2/1, 6.2.8p1/2). -/
  bitPreciseLayout : (width : Nat) → Nat × Nat
  /-- The types `ptrdiff_t`, `size_t`, `wchar_t`, `char16_t`, `char32_t`, `wint_t`, `intmax_t`, `uintmax_t`, `intptr_t` and `uintptr_t` (C23 7.21.1p2, 7.22.2.6p1). -/
  differences : IntegerType := .long
  sizes : IntegerType := .unsignedLong
  wideCharacters : IntegerType := .int
  characters16 : IntegerType := .unsignedShort
  characters32 : IntegerType := .unsignedInt
  wideOrEnd : IntegerType := .unsignedInt
  greatest : IntegerType := .long
  addresses : IntegerType := .long

/-- The floating types (C23 J.3.7). -/
structure FloatingProfile where
  /-- The formats of `float`, `double` and `long double` (C23 5.3.5.3.3p2/3, F.2.1p1). -/
  float : Floating.Format := .binary32
  double : Floating.Format := .binary64
  longDouble : Floating.Format
  /-- Whether there are decimal floating types (C23 6.2.5p13/3), and complex and imaginary ones (C23 6.2.5p15/2). -/
  hasDecimal : Bool
  hasComplex : Bool := true
  hasImaginary : Bool := false
  /-- The widths N of `_FloatN` and `_FloatNx` that there are (C23 H.2.2p4/3, H.2.4p1). -/
  interchange : List Nat
  extended : List Nat
  /-- The widths N of `_DecimalN` beside the three of every implementation with decimal types, and of `_DecimalNx` (C23 H.2.2p5/2, H.2.4p2/6). -/
  decimalInterchange : List Nat := []
  decimalExtended : List Nat := []
  /-- The widths of interchange formats that no type has, and that functions convert all the same (C23 H.2.3). -/
  encodings : List Nat := []
  decimalEncodings : List Nat := []
  /-- Whether Annex H holds (C23 6.10.10.4p1). -/
  hasInterchange : Bool := false
  /-- FLT_EVAL_METHOD and DEC_EVAL_METHOD (C23 5.3.5.3.3p26, 5.3.5.3.4p2). -/
  evaluation : Int := 0
  decimalEvaluation : Int := 0
  /-- FLT_ROUNDS at the start of a program (C23 5.3.5.3.3p23). -/
  rounding : Floating.Direction := .toNearest
  /-- Whether the four operations, and the conversions between integers, floating types and texts, give the exact result, rounded once as the mode says (C23 5.3.5.3.3p20/1, 6.3.2.4p3/2, 6.3.2.5p2/1, 6.4.5.3p4/4). -/
  isCorrectlyRounded : Bool := true
  /-- Whether arithmetic treats a subnormal number as zero (C23 5.3.5.3.3p14/1). -/
  flushesSubnormals : Bool := false
  /-- Whether a tiny result is known before it is rounded (C23 F.10.1p10). -/
  isTinyBefore : Bool := false
  /-- The sign of a NaN that an operation makes. -/
  isNanNegative : Bool
  /-- Whether a product and a sum are computed in one step where the program doesn't forbid it, and whether the pragma FP_CONTRACT is on when nobody says so (C23 6.5.1p8, 7.12.3p2). -/
  contracts : Bool := false
  isContractOn : Bool := true
  /-- The same of the pragma FENV_ACCESS (C23 7.6.2p2). -/
  isAccessOn : Bool := false
  /-- Whether Annex F and Annex G hold (C23 6.10.10.4p1). -/
  isIec60559 : Bool := true
  isComplexIec60559 : Bool := true

/-- How objects and pointers are stored (C23 J.3.9, J.3.11, J.3.16). -/
structure StorageProfile where
  /-- Whether the first byte of a number has its lowest bits (C23 6.2.6.1p2/1). -/
  isLittleEndian : Bool := true
  /-- Whether a decimal number has three digits of its coefficient in ten bits each, and not all of it as a binary number (C23 7.12.17.1p1/2). -/
  packsDecimals : Bool := false
  /-- How many bytes the standard integer types take and how they are aligned: `short`, `int`, `long`, `long long` and `bool` (C23 6.2.8p1/2, 6.5.4.5p5). -/
  integers : List (Nat × Nat) := [(2, 2), (4, 4), (8, 8), (8, 8), (1, 1)]
  /-- The same of `float`, `double` and `long double`. -/
  floating : List (Nat × Nat) := [(4, 4), (8, 8), (16, 16)]
  pointer : Nat × Nat := (8, 8)
  /-- The alignment of `max_align_t`, and the greatest one that can be asked for, for an object of any storage duration (C23 6.2.8p2/1, 6.2.8p3/2). -/
  greatestAlignment : Nat := 16
  greatestExtended : Nat := 2 ^ 28
  /-- The integer that a pointer with this address is, and the address of a pointer that is made from an integer (C23 6.3.3.3p5/2, 6.3.3.3p6/2). -/
  ofAddress : Nat → Int := fun address => address
  toAddress : Int → Nat := fun n => (n % 2 ^ 64).toNat
  /-- The address of a null pointer. -/
  null : Nat := 0
  /-- Where bit-fields can be longer than what is left of the unit, whether the rest stands in the next one (C23 6.7.3.2p13). -/
  straddles : Bool := false
  /-- Whether the first bit-field of a unit has its lowest bits (C23 6.7.3.2p13). -/
  isLowFirst : Bool := true
  /-- Whether a plain `int` is signed as the type of a bit-field (C23 6.7.3.1p7). -/
  isBitFieldSigned : Bool := true
  /-- The types that a bit-field can have beside those that the text names, and whether it can be atomic (C23 6.7.3.2p5). -/
  ofBitField : IntegerType → Bool
  hasAtomicBitFields : Bool := false
  /-- What an atomic version of a type with this size and alignment takes (C23 6.2.5p32/3). -/
  atomic : Nat × Nat → Nat × Nat := id
  /-- Whether operations on an atomic object of a size never need a lock, 2, or sometimes don't, 1, or always do, 0 (C23 7.17.5.1p1/2). -/
  lockFree : Nat → Nat := fun size => if size ≤ 8 then 2 else 0
  /-- Whether an access to an object from another thread than that with which it is associated is as any other one (C23 6.2.4p4/4, 6.2.4p5/2). -/
  sharesThreads : Bool := true

/-- Translation (C23 J.3.8, J.3.13, J.3.14). -/
structure TranslationProfile where
  /-- Where the file is that a header name between `<` and `>` means, or a resource (C23 6.10.3p2, 6.10.4.1p10), by its name. -/
  findHeader : String → List String
  /-- The same between quotation marks, with the file that has the directive (C23 6.10.3p3). -/
  findFile : (from_ name : String) → List String
  /-- How deep files can include one another (C23 6.10.3p6). -/
  depth : Nat
  /-- Whether the character constants of a condition have the values that they have in expressions, and whether one can be negative (C23 6.10.2p13). -/
  hasSameCharacters : Bool := true
  /-- Whether the operator `#` puts a `\` in front of the one that begins a universal character name (C23 6.10.5.3p2). -/
  escapesUniversal : Bool := true
  /-- The names of header files that a pragma has (C23 6.10.8p1). None of them has a meaning here. -/
  knowsPragma : List String → Bool := fun _ => false
  /-- The date and the time of a translation, as `__DATE__` and `__TIME__` have them, where nobody knows them (C23 6.10.10.2p1). -/
  unknownDate : String := "??? ?? ????"
  unknownTime : String := "??:??:??"
  /-- The macros that the implementation defines itself, as it would define them in a program (C23 6.10.10.1p2/2). -/
  macros : List (String × String)
  /-- Which of the conditional features there are not: `__STDC_NO_ATOMICS__`, `__STDC_NO_THREADS__` and `__STDC_NO_VLA__` (C23 6.10.10.4p1). -/
  hasAtomics : Bool := true
  hasThreads : Bool := true
  hasVariableLength : Bool := true
  /-- Whether the composite type of an enumeration and an integer type is the enumeration (C23 6.2.7p3/15). -/
  prefersEnumeration : Bool := true
  /-- Whether a type is inferred where the declarator is a pointer, an array or a function, and where there is none or more than one (C23 6.7.10p2). -/
  infersDerived : Bool := false
  infersSeveral : Bool := false
  /-- Whether other expressions than those of the text are constant (C23 6.6p14). -/
  hasExtendedConstants : Bool := false
  /-- Whether an expression in a constant one that isn't evaluated can have what a constant one must not have: an assignment, `++`, `--`, a call or a comma (C23 6.6p3). -/
  acceptsUnevaluated : Bool := true
  /-- Whether a pointer to a function can be converted to one to an object and back, which the text leaves undefined (C23 J.5.8p1). -/
  castsFunctions : Bool := true
  /-- Names that are reserved, and that a program defines as macros all the same to ask the system for something. -/
  definable : List String := []
  /-- Whether a program can have other names that are reserved for any use, as long as nobody else has them. The text leaves that undefined (C23 6.4.3.1p8, 6.4.3.1p9), and no document of a compiler says it. -/
  allowsReserved : Bool := false
  /-- Whether it conforms to Annex L (C23 L.1p2). -/
  isAnalyzable : Bool := false
  /-- Whether this is a hosted implementation (C23 4p7). -/
  isHosted : Bool := true

/-- The library, and what runs a program (C23 J.3.3, J.3.12, J.3.15, J.4). -/
structure LibraryProfile where
  /-- The signals beside those of the text, with their numbers, and those that are an exception of an arithmetic operation (C23 7.14.1p4, 7.14.2.1p3). -/
  signals : List (String × Nat)
  computational : List Nat
  /-- The locales that there are, the one with the name `"C"` first, and the name of the native one, for which a program asks with an empty string (C23 7.11.2p3). -/
  locales : List Locale := [.c]
  native : String := "C"
  /-- Whether a mathematical function sets `errno`, and whether it raises exceptions (C23 7.12.1p15). -/
  mathSetsErrno : Bool := true
  mathRaises : Bool := true
  /-- How many units in the last place a mathematical function can be away from the exact result, when that is rounded (C23 5.3.5.3.3p20). -/
  accuracy : Nat := 0
  /-- Whether a request for no bytes gives a null pointer (C23 7.24.4.1p1). -/
  zeroIsNull : Bool := false
  /-- The value of CLOCKS_PER_SEC, the bases of `timespec_get` with their numbers and their resolutions in nanoseconds, and the name of the local time zone, which is that of UTC everywhere here (C23 7.29.1p1/4, 7.29.1p2). Calendar times
  are seconds since the beginning of 1970 (C23 7.29.2.5p2/2, 7.29.2.6p3/1). -/
  clocksPerSecond : Nat := 1000000
  timeBases : List (String × Nat × Nat) := [("TIME_UTC", 1, 1)]
  zone : String := "UTC"
  /-- The form of a status with which a program ends (C23 7.24.5.4p5), and that of an end by a signal (C23 7.24.5.1p2/3). -/
  status : Int → Int := fun n => n % 256
  ofSignal : Nat → Int := fun n => 128 + n
  /-- Whether a signal is treated in the default way again when its handler is called (C23 7.14.2.1p3/1), and the signals of which the default way is that nothing happens (C23 7.14.1p4/3). -/
  resetsHandler : Bool := true
  quiet : List Nat := []
  /-- The names of the signals that no program can handle (C23 7.14.2.1p8/2). -/
  fixed : List Nat := []
  /-- More storage than this is never allocated at once (C23 7.24.4.1p1/7). -/
  mostStorage : Nat := 2 ^ 31
  /-- Whether the host has something that runs commands (C23 7.24.5.8p3/1). -/
  hasCommands : Bool := false
  /-- The type of the fast integer types, where it is wide enough (C23 7.22.2.4). -/
  fast : Option IntegerType := some .long
  /-- The value of RAND_MAX (C23 7.24.3.1p6). -/
  greatestRandom : Nat := 2147483647
  /-- How many bytes a stream collects that is fully buffered (C23 7.23.3p3). -/
  buffer : Nat := 4096
  /-- Whether the functions of Annex K are there, and whether the handler for a broken runtime constraint ends the program when it has registered none (C23 K.3.1.1p3, K.3.6.2.1p4). -/
  hasBounds : Bool := false
  abortsOnConstraint : Bool := true
  /-- What a program is told when a function fails (C23 7.26.6.3p3). -/
  errors : List (String × Nat × String)

/-- An implementation. -/
structure Profile where
  name : String
  characters : CharacterProfile
  integers : IntegerProfile
  floating : FloatingProfile
  storage : StorageProfile
  translation : TranslationProfile
  library : LibraryProfile

end IsoC
