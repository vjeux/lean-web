import IsoC.Floating.Number
import IsoC.Locale
import IsoC.Types


/-!
# What an implementation chooses

Everything that C23 calls implementation-defined, as fields: Annex J.3 has the list, and each field says which paragraph leaves it open. What a program means is a function of a profile and never asks it
for anything that isn't here. What the text leaves unspecified is no part of it, since nobody has to say how that comes out (C23 3.5.4p1/2); nor is what nobody defines at all.

`IsoC.Profile.Gnu` has the values of GCC and of Clang.
-/

namespace IsoC

/-- Characters, and what stands for them in a program (C23 J.3.3, J.3.4, J.3.5). -/
structure CharacterProfile where
  /-- The characters that the bytes of a source file are, where they are any (C23 5.2.1.2p1/2, 5.3.2p2/3, 5.3.2p2/2). -/
  ofSource : List UInt8 → Option (List Char)
  /-- The edition of Unicode that says which characters an identifier can have (C23 6.4.3.1p2/1, 6.4.3.1p2/2). -/
  unicode : Unicode.Database := Unicode.reference
  /-- Whether an identifier can have a `$` (C23 6.4.3.1p2/4). -/
  hasDollar : Bool := true
  /-- How many characters of an identifier count, for a name with external linkage and for every other one; none where all do (C23 6.4.3.1p13/2). -/
  significant : Option Nat × Option Nat := (none, none)
  /-- The literal encoding, which has the values of the execution character set: the bytes of a character in a string literal (C23 5.3.1p1/4, 6.2.9p1/1, 6.4.5.5p2/4, 5.2.1.2p1/16, 5.3.1p3/11, 5.3.1p3/12, 6.2.9p1/2, 6.4.6p6/7). -/
  literal : Char → List UInt8
  /-- The wide literal encoding (C23 6.2.9p2/1, 6.2.9p2/2 to 6.2.9p2/4). -/
  wide : Char → List Nat
  /-- What `\a`, `\b`, `\f`, `\n`, `\r`, `\t` and `\v` are, in this order (C23 5.3.3p3/1, 5.3.1p3/14). -/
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
  /-- The number of bits in a byte (C23 3.7p1/2). -/
  byteBits : Nat := 8
  /-- The widths of `short`, `int`, `long` and `long long`, in bits. Those of the character types are that of a byte (C23 5.3.5.3.2p1/7, 5.3.5.3.2p1/2, 6.2.5p10). -/
  widths : Nat × Nat × Nat × Nat := (16, 32, 64, 64)
  /-- Whether `char` behaves as `signed char` (C23 6.2.5p20/2), and with it which value a `char` has that no basic character is (C23 6.2.5p3/3, 6.2.5p3/1, 6.2.5p3/2). -/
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
  /-- The type that an enumeration without a fixed one is compatible with, by the values of its constants (C23 6.7.3.3p13/1, 6.7.3.3p13/2). -/
  ofEnumeration : List Int → IntegerType
  /-- How many bytes a bit-precise type takes, and how it is aligned (C23 6.2.6.1p2/1, 6.2.8p1/2). -/
  bitPreciseLayout : (width : Nat) → Nat × Nat
  /-- The types `ptrdiff_t`, `size_t`, `wchar_t`, `char16_t`, `char32_t`, `wint_t`, `intmax_t`, `uintmax_t`, `intptr_t` and `uintptr_t` (C23 7.21.1p2, 7.22.2.6p1). -/
  differences : IntegerType := .long
  sizes : IntegerType := .unsignedLong
  /-- C23 3.10.3p1/2 -/
  wideCharacters : IntegerType := .int
  characters16 : IntegerType := .unsignedShort
  characters32 : IntegerType := .unsignedInt
  wideOrEnd : IntegerType := .unsignedInt
  greatest : IntegerType := .long
  addresses : IntegerType := .long
  /-- The type `sig_atomic_t` (C23 7.14.1p2). -/
  signals : IntegerType := .int
  /-- The types `clock_t` and `time_t`, whose range is that of the times that there can be (C23 7.29.1p4, 7.29.1p5/1). -/
  clocks : IntegerType := .long
  times : IntegerType := .long
  /-- The type of `tv_nsec` (C23 7.29.1p5/5). -/
  nanoseconds : IntegerType := .long

/-- The floating types (C23 J.3.7). -/
structure FloatingProfile where
  /-- The formats of `float`, `double` and `long double` (C23 5.3.5.3.3p2/3, F.2.1p1). -/
  float : Floating.Format := .binary32
  double : Floating.Format := .binary64
  /-- C23 F.2.1p1/1 to F.2.1p1/4 -/
  longDouble : Floating.Format
  /-- Whether there are decimal floating types (C23 6.2.5p13/3), and complex and imaginary ones (C23 6.2.5p15/2, F.1p4/1). -/
  hasDecimal : Bool
  hasComplex : Bool := true
  hasImaginary : Bool := false
  /-- The widths N of `_FloatN` and `_FloatNx` that there are (C23 H.2.2p4/3, H.2.4p1). -/
  interchange : List Nat
  /-- C23 H.2.4p2/7 -/
  extended : List Nat
  /-- The widths N of `_DecimalN` beside the three of every implementation with decimal types, and of `_DecimalNx` (C23 H.2.2p5/2, H.2.4p2/6). -/
  decimalInterchange : List Nat := []
  decimalExtended : List Nat := []
  /-- The widths of interchange formats that no type has, and that functions convert all the same (C23 H.2.3, H.11.4.1p1/2, H.11.4.1p1/3). -/
  encodings : List Nat := []
  decimalEncodings : List Nat := []
  /-- Whether Annex H holds (C23 6.10.10.4p1). -/
  hasInterchange : Bool := false
  /-- FLT_EVAL_METHOD and DEC_EVAL_METHOD (C23 5.3.5.3.3p26/4, 5.3.5.3.3p26/5, 5.3.5.3.3p26/9, 5.3.5.3.4p2). -/
  evaluation : Int := 0
  /-- C23 5.3.5.3.4p2/2, 5.3.5.3.4p2/3 -/
  decimalEvaluation : Int := 0
  /-- FLT_ROUNDS at the start of a program (C23 5.3.5.3.3p23/1). -/
  rounding : Floating.Direction := .toNearest
  /-- How many units in the last place the result of one of the four operations can be away from the exact one that is rounded as the mode says, and that of a conversion between an integer, a floating type and a text
  (C23 5.3.5.3.3p20/1, 6.3.2.4p3/2, 6.3.2.5p2/1). With Annex F it is none (C23 F.3p1, F.5p2). -/
  accuracy : Nat := 0
  /-- C23 5.3.5.3.3p34/1, 5.3.5.3.3p34/2 -/
  conversionAccuracy : Nat := 0
  /-- Which value a constant with decimal digits has that isn't exact, by its spelling, and a hexadecimal one where FLT_RADIX is no power of 2: the nearest one for 0, and the one next to it above or below that for a positive or a negative
  number (C23 6.4.5.3p4/4). -/
  missesConstant : String → Int := fun _ => 0
  /-- Whether arithmetic treats a subnormal number as zero (C23 5.3.5.3.3p14/1, 5.3.5.3.3p14/2 to 5.3.5.3.3p14/4). -/
  flushesSubnormals : Bool := false
  /-- Whether a tiny result is known before it is rounded (C23 F.10.1p10). -/
  isTinyBefore : Bool := false
  /-- Whether every operation and function raises “invalid” for a signaling NaN, as the annex recommends (C23 F.2.2p8). Where that isn't so, nobody knows whether one does (C23 F.2.2p3/3). -/
  signalsNans : Bool := false
  /-- Whether an assignment to an object with the format of its value converts that, so that a signaling NaN is heard, and doesn't copy it (C23 F.3p4/1), and whether `return` does (C23 F.3p4/2). -/
  assignsByConversion : Bool := false
  /-- C23 F.3p4/2 -/
  returnsByConversion : Bool := false
  /-- Whether binary types can be rounded to the nearest number, and away from zero where two are as near (C23 F.3p10/2, 7.6.1p13/3). -/
  hasTiesAway : Bool := false
  /-- Payloads that no program can set in a NaN although they have room (C23 F.10.14.1p1/4), by the format and the number that stands for it. -/
  refusesPayload : Floating.Format → Floating.Number → Bool := fun _ own => own.isNegative
  /-- The formats of `_FloatNx` and `_DecimalNx` by their N: each with at least as many digits and as great exponents as Table H.5 asks for (C23 H.2.4p1/1, H.2.4p1/4 to H.2.4p1/8), which `Profile.faults` looks at. -/
  extendedFormat : Nat → Floating.Format := fun width => if width = 32 then double else if width = 64 then longDouble else (Floating.Format.binary 256).getD .binary128
  decimalExtendedFormat : Nat → Floating.Format := fun width => if width = 64 then .decimal128 else (Floating.Format.decimal 256).getD .decimal128
  /-- Where FLT_RADIX isn't 2: the type in whose format operations and constants of a binary type of Annex H are evaluated (C23 H.3p2/8). -/
  evaluatesBinary : FloatingType → FloatingType := id
  /-- The names of the operations that are as fast as the header says by `FP_FAST_…` (C23 7.12.1p14 to 7.12.1p17, H.11.2p3 to H.11.2p8, 7.12.1p14/1 to 7.12.1p14/7, 7.12.1p15/1 to 7.12.1p15/3, 7.12.1p16/1 to 7.12.1p16/5, 7.12.1p17/1 to
  7.12.1p17/3, H.11.2p4). -/
  fast : List String := []
  /-- The sign of a NaN that an operation makes. -/
  isNanNegative : Bool
  /-- Where FLT_RADIX is 10: whether the pragmas and the functions that set a direction of rounding for standard types set that for decimal types, too, and the other way round (C23 7.6.4p2/4, 7.6.6.7p3/1). -/
  sharesDirection : Bool := false
  /-- Whether a product and a sum with it are computed in one step where the program doesn't forbid it, and whether the pragma FP_CONTRACT is on when nobody says so (C23 6.5.1p8, 7.12.3p2). -/
  contracts : Bool := false
  /-- C23 7.12.3p2/6 -/
  isContractOn : Bool := true
  /-- The same of the pragma FENV_ACCESS (C23 7.6.2p2/8). -/
  isAccessOn : Bool := false
  /-- Whether Annex F and Annex G hold (C23 6.10.10.4p1, 5.3.5.3.3p1/3, F.1p3). -/
  isIec60559 : Bool := true
  /-- C23 5.3.5.3.3p1/4, G.1p1/2 -/
  isComplexIec60559 : Bool := true

/-- Whether Annex H holds, which an implementation says by `__STDC_IEC_60559_TYPES__`: it chooses that, and can only do so with Annex F for binary or for decimal types (C23 H.1p2/1, H.1p2/2). -/
def FloatingProfile.hasAnnexH (own : FloatingProfile) : Bool := own.hasInterchange && (own.isIec60559 || own.hasDecimal)

/-- An order of bytes: the lowest ones first, the highest ones first, or another one (C23 7.18.2p3/3). That says for a number of so many bytes at which place each one stands, counted from the lowest one, and is its own inverse. -/
inductive ByteOrder where
  | little
  | big
  | other (placeOf : (size number : Nat) → Nat)

/-- How objects and pointers are stored (C23 J.3.9, J.3.11, J.3.16). -/
structure StorageProfile where
  /-- In which order the bytes of a number stand (C23 6.2.6.1p2/1). -/
  order : ByteOrder := .little
  /-- Whether a decimal number has three digits of its coefficient in ten bits each, and not all of it as a binary number (C23 7.12.17.1p1/2). -/
  packsDecimals : Bool := false
  /-- How many bytes the standard integer types take and how they are aligned: `short`, `int`, `long`, `long long` and `bool` (C23 6.2.8p1/2, 6.5.4.5p5). -/
  integers : List (Nat × Nat) := [(2, 2), (4, 4), (8, 8), (8, 8), (1, 1)]
  /-- The same of `float`, `double` and `long double`. -/
  floating : List (Nat × Nat) := [(4, 4), (8, 8), (16, 16)]
  /-- C23 6.2.5p33/1 to 6.2.5p33/5 -/
  pointer : Nat × Nat := (8, 8)
  /-- The alignment of `max_align_t`, and the greatest one that can be asked for, for an object of any storage duration (C23 6.2.8p2/1, 6.2.8p3/2). -/
  greatestAlignment : Nat := 16
  greatestExtended : Nat := 2 ^ 28
  /-- The integer that a pointer with this address is, and the address of a pointer that is made from an integer (C23 6.3.3.3p5/2, 6.3.3.3p6/2). -/
  ofAddress : Nat → Int := fun address => address
  toAddress : Int → Nat := fun n => (n % 2 ^ 64).toNat
  /-- The address of a null pointer. -/
  null : Nat := 0
  /-- Where bit-fields can be longer than what is left of the unit, whether the rest stands in the next one (C23 6.7.3.2p13/3). -/
  straddles : Bool := false
  /-- Whether the first bit-field of a unit has its lowest bits (C23 6.7.3.2p13). -/
  isLowFirst : Bool := true
  /-- Whether a plain `int` is signed as the type of a bit-field (C23 6.7.3.1p7). -/
  isBitFieldSigned : Bool := true
  /-- The types that a bit-field can have beside those that the text names, and whether it can be atomic (C23 6.7.3.2p5). -/
  ofBitField : IntegerType → Bool
  /-- C23 6.7.3.2p5/2 -/
  hasAtomicBitFields : Bool := false
  /-- What an atomic version of a type with this size and alignment takes (C23 6.2.5p32/3). -/
  atomic : Nat × Nat → Nat × Nat := id
  /-- Whether operations on an atomic object of a size never need a lock, 2, or sometimes don't, 1, or always do, 0 (C23 7.17.5.1p1/2, 7.17.6p3). -/
  lockFree : Nat → Nat := fun size => if size ≤ 8 then 2 else 0
  /-- Whether an access to an object from another thread than that with which it is associated is as any other one (C23 6.2.4p4/4, 6.2.4p5/2). -/
  sharesThreads : Bool := true

/-- Translation (C23 J.3.8, J.3.13, J.3.14). -/
structure TranslationProfile where
  /-- Where the file is that a header name between `<` and `>` means, or a resource (C23 6.4.8p2/1, 6.10.3p2, 6.10.4.1p10), by its name. -/
  findHeader : String → List String
  /-- The same between quotation marks, with the file that has the directive (C23 6.10.3p3, 6.10.3p5/1 to 6.10.3p5/3). -/
  findFile : (from_ name : String) → List String
  /-- How deep files can include one another (C23 6.10.3p6). -/
  depth : Nat
  /-- Whether the character constants of a condition have the values that they have in expressions, and whether one can be negative (C23 6.10.2p13). -/
  hasSameCharacters : Bool := true
  /-- Whether the operator `#` puts a `\` in front of the one that begins a universal character name (C23 6.10.5.3p2). -/
  escapesUniversal : Bool := true
  /-- Pragmas that the implementation documents as making a translation fail or go wrong, by their tokens (C23 6.10.8p1/4). Every other one is ignored. -/
  breaksAt : List String → Bool := fun _ => false
  /-- The date and the time of a translation, as `__DATE__` and `__TIME__` have them, where nobody knows them (C23 6.10.10.2p1). -/
  unknownDate : String := "??? ?? ????"
  unknownTime : String := "??:??:??"
  /-- The macros that the implementation defines itself, as it would define them in a program (C23 6.10.10.1p2/2). -/
  macros : List (String × String)
  /-- Which of the conditional features there are not: `__STDC_NO_ATOMICS__`, `__STDC_NO_THREADS__` and `__STDC_NO_VLA__` (C23 6.10.10.4p1). -/
  hasAtomics : Bool := true
  /-- C23 5.2.2.5p1/4 -/
  hasThreads : Bool := true
  hasVariableLength : Bool := true
  /-- Whether the composite type of an enumeration and an integer type is the enumeration (C23 6.2.7p3/15). -/
  prefersEnumeration : Bool := true
  /-- Whether a type is inferred where the declarator is a pointer to something, which is then as if it stood at the place of `auto` (C23 6.7.10p2/4), and where there is more than one (C23 J.3.13p1/3, 6.7.10p2/5, 6.7.10p2/6). -/
  infersDerived : Bool := false
  /-- C23 6.7.1p12/2 -/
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
  /-- Whether this is a hosted implementation (C23 4p7/1, 4p7/2). In a freestanding one a program begins with this function, which gets and returns what it likes, when that returns the program is over, and there are headers besides those
  that C23 4p7 asks for (C23 5.2.2.2p1, 5.2.2.2p2). -/
  isHosted : Bool := true
  start : String := "main"
  /-- Another type of the result and of the parameters that `main` can be defined with (C23 5.2.2.3.2p1/7). It gets at most three arguments: how many strings there are, these, and the environment. -/
  startsWith : Tags → Ty → List Ty → Bool := fun _ _ _ => false
  providesHeader : String → Bool := fun _ => true

/-- What an implementation does when a signal occurs for which there is a handler, before it calls that (C23 7.14.2.1p3/1). -/
inductive AtSignal where
  | resets
  | holds (signals : List Nat)
  | nothing

/-- The library, and what runs a program (C23 J.3.3, J.3.12, J.3.15, J.4). -/
structure LibraryProfile where
  /-- What a mathematical function does where this clause leaves it to the implementation, from its name, its arguments, and the answer that Annex F has for them: errors beside those that each function lists, and the value that it returns
  for an error (C23 7.12.2p2/2, 7.12.2p2/4, 7.12.2p3/2, 7.12.2p3/3, 7.12.2p4/2, 7.12.2p6/3). -/
  ofError : String → List Floating.Number → Floating.Answer → Floating.Answer := fun _ _ own => own
  /-- Whether an argument that is a signaling NaN is a domain error (C23 7.12.2p2/3). -/
  isSignalingError : Bool := false
  /-- Whether a result that underflows sets `errno`, where a function sets it at all, and whether it raises the exception, where a function raises any (C23 7.12.2p6/3). Annex F asks for the latter (C23 F.10.1p9). -/
  underflowSetsErrno : Bool := true
  underflowRaises : Bool := true
  /-- The signals beside those of the text, with their numbers, and those that are an exception of an arithmetic operation (C23 7.14.1p4/2, 7.14.2.1p3). -/
  signals : List (String × Nat)
  computational : List Nat
  /-- The locales that there are, the one with the name `"C"` first, and the name of the native one, for which a program asks with an empty string (C23 7.11.2p3). -/
  locales : List Locale := [.c]
  native : String := "C"
  /-- Whether a mathematical function sets `errno`, and whether it raises exceptions (C23 7.12.1p15). -/
  mathSetsErrno : Bool := true
  mathRaises : Bool := true
  /-- Whether the functions that C23 doesn't bind to an operation of ISO/IEC 60559 round in the direction that holds, and not to the nearest number (C23 F.10.1p13). -/
  mathHonorsDirection : Bool := true
  /-- How many units in the last place a mathematical function can be away from the exact result, when that is rounded (C23 5.3.5.3.3p20). -/
  accuracy : Nat := 0
  /-- Whether `fmod`, `remainder` and `remquo` give 0 for a divisor that is 0, and no domain error (C23 7.12.11.1p3/2, 7.12.11.2p3/2, 7.12.11.3p3/2), where Annex F doesn't say that (C23 F.10.8.1p1/2); and how many bits of the quotient `remquo`
  keeps (C23 7.12.11.3p2/2). -/
  dividesByZero : Bool := false
  quotientBits : Nat := 3
  /-- Whether `feraiseexcept` raises “inexact” with “overflow” and “underflow” (C23 7.6.5.4p2/3). -/
  raisesInexact : Bool := false
  /-- Whether a request for no bytes gives a null pointer (C23 7.24.4.1p1). -/
  zeroIsNull : Bool := false
  /-- The value of CLOCKS_PER_SEC (C23 7.29.1p2/4), and the bases of `timespec_get` that there are, with their numbers and their resolutions in nanoseconds (C23 7.29.1p2/6 to 7.29.1p2/9, 7.29.1p3/1 to 7.29.1p3/3). The number of TIME_THREAD_ACTIVE is that
  for the first thread, and behind it there has to be room for the other ones. -/
  clocksPerSecond : Nat := 1000000
  timeBases : List (String × Nat × Nat) := [("TIME_UTC", 1, 1)]
  /-- The local time (C23 7.29.1p1/4), and whether `localtime` has an object of its own, and not the one of `gmtime` (C23 7.29.3.1p2/2). -/
  zone : Calendar.Zone := {}
  localHasOwn : Bool := false
  /-- The form of a status with which a program ends (C23 7.24.5.4p5/2 to 7.24.5.4p5/4), and that of an end by a signal (C23 7.24.5.1p2/3). -/
  status : Int → Int := fun n => n % 256
  ofSignal : Nat → Int := fun n => 128 + n
  /-- What happens first when the handler of a signal is called: it is treated in the default way again, or these signals don't come until the handler has returned, itself among them, or nothing (C23 7.14.2.1p3/1). -/
  onSignal : Nat → AtSignal := fun _ => .resets
  /-- The signals of which the default way is that nothing happens (C23 7.14.1p4/3), and those that are ignored when a program starts (C23 7.14.2.1p6/1 to 7.14.2.1p6/5). -/
  quiet : List Nat := []
  ignored : List Nat := []
  /-- The names of the signals that no program can handle (C23 7.14.2.1p8/2). -/
  fixed : List Nat := []
  /-- Files: whether a text stream ends with a new line when it is closed without one, and whether spaces in front of the end of a line are read again (C23 7.23.2p2/2, 7.23.2p2/9); how many null characters stand behind a binary stream when it is
  closed (C23 7.23.2p3/3); whether what is behind the last byte that a text stream has written goes (C23 7.23.3p2/2); which names a file can have (C23 7.23.3p8/2), and whether one can be open twice (C23 7.23.3p8/3); whether `remove` and `rename`
  work on a file that is open, and on one whose new name is there already (C23 7.23.4.1p2/3, 7.23.4.2p2/3); and which changes of a mode `freopen` makes, from the one before to the new one, each as whether it reads and whether it writes
  (C23 7.23.5.4p3/2). -/
  endsLines : Bool := false
  keepsTrailingSpace : Bool := true
  /-- Whether a stream that appends begins at the end of its file (C23 7.23.3p1/3), whether a file is there that nothing was written to (C23 7.23.3p4/4), whether a text stream for update is a binary one (C23 7.23.5.3p7/3), and whether `fseek` knows
  where a binary stream ends (C23 7.23.9.2p3/3). -/
  appendsFromEnd : Bool := false
  keepsEmptyFiles : Bool := true
  updatesAsBinary : Bool := false
  knowsBinaryEnd : Bool := true
  /-- How many files can be open at once: opening more fails (C23 7.23.5.3p9/2, 7.23.4.3p4/2, 7.23.1p4/9, 7.23.4.3p3, K.3.5.2.1p5/3). -/
  mostOpen : Nat := 1024
  /-- Whether `abort` and `_Exit` close the streams that are open, and give on what these have written (C23 7.24.5.1p2/2, 7.24.5.5p2/4). -/
  closesOnAbort : Bool := false
  closesAtOnce : Bool := false
  nullsBehindBinary : Nat := 0
  truncatesText : Bool := false
  isFileName : String → Bool := fun name => name ≠ ""
  opensTwice : Bool := true
  removesOpen : Bool := true
  replacesExisting : Bool := true
  /-- C23 K.3.5.3.2p5/2 -/
  changesMode : Bool × Bool → Bool × Bool → Bool := fun _ _ => true
  /-- How numbers and pointers are written: an infinity as `infinity`, and not as `inf`; what stands in the parentheses behind `nan`, where there are any (C23 7.23.6.2p8/16, 7.23.6.2p8/17), and how long that gets (C23 7.23.1p4/12 to 7.23.1p4/17); the
  text of a pointer by its address, or of a null pointer (C23 7.23.6.2p8/58); and whether there is a conversion `B` (C23 7.23.6.2p8/10, 7.23.6.2p8/11). -/
  writesInfinityWhole : Bool := false
  sequenceOfNan : Floating.Number → Option String := fun _ => none
  longestNan : Nat := 4
  writesPointer : Option Nat → String := fun address => match address with | some n => "0x" ++ String.ofList (Nat.toDigits 16 n) | none => "(nil)"
  /-- C23 7.23.6.2p8/10, 7.23.6.2p8/11, 7.31.2.2p8/10, 7.31.2.2p8/11 -/
  convertsB : Bool := true
  /-- Whether a `-` between two characters of a scanlist is for all from the one to the other one (C23 7.23.6.3p12/38, 7.31.2.3p12/33). -/
  hasRanges : Bool := true
  /-- Whether `strtod` and the like set `errno` for a number that is too small, and raise an exception for it (C23 7.24.2.6p13, 7.24.2.7p10/6, 7.31.4.2.2p11, 7.31.4.2.3p10). -/
  textUnderflowSetsErrno : Bool := true
  textUnderflowRaises : Bool := true
  /-- Whether the conversion states inside of the functions for multibyte characters are those of a thread, which begins with the initial one (C23 7.24.8.1p1/4, 7.30.2.1p1/3, 7.31.6.4.1p1/3, 7.31.6.5.1p1/3). -/
  statesPerThread : Bool := false
  /-- Whether a call of these functions with their own state can be at the same time as another one (C23 7.24.8.1p1/6). -/
  statesAreAlone : Bool := false
  /-- How many threads, and how many keys for specific storage, there can be at once (C23 7.28.5.1p4/1, 7.28.6.1p6/1), and how often the destructors are called again when a thread ends: TSS_DTOR_ITERATIONS (C23 7.28.1p3/5). -/
  mostThreads : Nat := 32768
  mostKeys : Nat := 1024
  /-- C23 7.28.1p3/5 -/
  destructorRounds : Nat := 4
  /-- More storage than this is never allocated at once (C23 7.24.4.1p1/7). -/
  mostStorage : Nat := 2 ^ 31
  /-- What runs commands, where the host has something that does (C23 7.24.5.8p3/1): the value that a command gives, or none where it ends the program or lets it go wrong (C23 7.24.5.8p2/2). -/
  runs : Option (String → Option Int) := none
  /-- The signed type that is taken for the fastest one with at least so many bits; none for the smallest one (C23 7.22.2.4p1, 7.22.2.4p2). -/
  fast : Nat → Option IntegerType := fun width => if width ≤ 8 then none else some .long
  /-- The value of RAND_MAX (C23 7.24.3.1p6). -/
  greatestRandom : Nat := 2147483647
  /-- How many bytes a stream collects that is fully buffered (C23 7.23.3p3). -/
  buffer : Nat := 4096
  /-- Whether the functions of Annex K are there, and whether the handler for a broken runtime constraint ends the program when it has registered none (C23 K.3.1.1p3, K.3.6.2.1p4, K.2p2). -/
  hasBounds : Bool := false
  abortsOnConstraint : Bool := true
  /-- What a program is told when a function fails (C23 7.26.6.3p3, 7.5p4). -/
  errors : List (String × Nat × String)

/-- An implementation (C23 3.5.1p1/2). -/
structure Profile where
  name : String
  characters : CharacterProfile
  integers : IntegerProfile
  floating : FloatingProfile
  storage : StorageProfile
  translation : TranslationProfile
  library : LibraryProfile

end IsoC
