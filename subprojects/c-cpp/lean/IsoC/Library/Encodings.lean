import IsoC.Floating.Encoding
import IsoC.Library.Math
import IsoC.Library.Print
import IsoC.Library.Utilities

/-!
# Numbers as the bytes of an interchange format

C23 7.12.17, H.11.4, H.12.4 and H.12.5: what one implementation writes into such bytes another one can read. The bytes stand in an array of `unsigned char` in the order that the implementation has for its own numbers.
-/

namespace IsoC.Library.Encodings

open Floating

/-- An encoding: which format, how wide, and whether three decimal digits are ten bits. -/
structure Encoding where
  format : Format
  width : Nat
  isPacked : Bool := false

/-- The names of the encodings in the names of functions: `f16`, `bind32`, `decd32`. -/
def binary : List (String × Encoding) := Math.binaryWidths.filterMap fun width => (Format.binary width).map fun format => (s!"f{width}", ({ format, width } : Encoding))
def decimal : List (String × Encoding) :=
  ([32, 64, 128] ++ Math.decimalWidths).flatMap fun width => ((Format.decimal width).map fun format => [(s!"bind{width}", ({ format, width } : Encoding)), (s!"decd{width}", { format, width, isPacked := true })]).getD []

/-- The number in such an array (C23 7.12.17.3p2, 7.12.17.5p2, H.11.4.2.3p2). -/
def readAt (own : Encoding) (encptr : Pointer) : Lib Number := do
  let bytes ← readCharacters encptr (own.width / 8)
  return Floating.decode own.format own.width own.isPacked (ofBytes ((← profile).ordered bytes))

/-- A number goes into such an array (C23 7.12.17.2p2, 7.12.17.4p2, H.11.4.2.2p2). -/
def writeAt (own : Encoding) (encptr : Pointer) (x : Number) : Lib Unit := do
  writeCharacters encptr ((← profile).ordered (toBytes (own.width / 8) (Floating.encode own.format own.width own.isPacked x)))

/-- C23 7.12.17.2, 7.12.17.4 and H.11.4.2.2 -/
def encodeFrom (own : Encoding) (type : FloatingType) (encptr xptr : Pointer) : Lib Unit := do
  let .floating x ← load xptr (.floating type) | unsupported "7.12.17.1" 1
  writeAt own encptr x

/-- C23 7.12.17.3, 7.12.17.5 and H.11.4.2.3 -/
def decodeTo (own : Encoding) (type : FloatingType) (xptr encptr : Pointer) : Lib Unit := do
  store xptr (.floating type) (.floating (← readAt own encptr))

/-- C23 H.11.4.3.2 and H.11.4.3.3: from one encoding to another one, rounded as the mode says. -/
def convert (to from_ : Encoding) (encMptr encNptr : Pointer) : Lib Unit := do
  let (x, flags) := Floating.convert from_.format to.format (← modeFor (to.format.base = 10)) (← readAt from_ encNptr)
  raise flags
  writeAt to encMptr x

/-- C23 H.12.4.2 and H.12.4.3 -/
def strfromenc (own : Encoding) (type : FloatingType) (s : Pointer) (n : Nat) (format encptr : Pointer) : Lib Int := do
  strfrom type (if own.format.base = 10 then "7.24.2.5" else "7.24.2.4") s n format (← readAt own encptr)

/-- C23 H.12.5.2 to H.12.5.5 -/
def strtoenc (isWide : Bool) (own : Encoding) (encptr nptr endptr : Pointer) : Lib Unit := do
  writeAt own encptr (← realAt isWide own.format nptr endptr)

/-- The type for numbers of an encoding. -/
def typeOf (own : Encoding) : FloatingType :=
  if own.format.base = 2 then .interchange own.width
  else match own.width with
    | 32 => .decimal32
    | 64 => .decimal64
    | 128 => .decimal128
    | width => .decimalInterchange width

/-- The name of an encoding behind that of a width: `f32encf64`, `d32encbind64`. -/
def conversions (all : List (String × Encoding)) (front : String) : List Entry :=
  all.flatMap fun (_, to) => (all.filter fun (_, from_) => from_.width ≠ to.width && from_.isPacked = to.isPacked).map fun (name, from_) => entry s!"{front}{to.width}enc{name}" (convert to from_)

def entries : List Entry :=
  ((binary ++ decimal).flatMap fun (name, own) =>
    [entry ("encode" ++ name) (encodeFrom own (typeOf own)), entry ("decode" ++ name) (decodeTo own (typeOf own)), entry ("strfromenc" ++ name) (strfromenc own (typeOf own)), entry ("strtoenc" ++ name) (strtoenc false own),
      entry ("wcstoenc" ++ name) (strtoenc true own)])
    ++ conversions binary "f" ++ conversions decimal "d"
    ++ (Math.suffixes.filter fun (_, type) => !type.isStandard).flatMap fun (suffix, type) =>
      [entry ("strfrom" ++ suffix) (strfrom type (if type.isDecimal then "7.24.2.5" else "7.24.2.4")), entry ("strto" ++ suffix) (strtod false type), entry ("wcsto" ++ suffix) (strtod true type)]

end IsoC.Library.Encodings
