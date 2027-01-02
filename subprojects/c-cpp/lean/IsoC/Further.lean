import IsoC.Conversions

/-!
# The types of Annex H by their names

C23 H.5 and H.7. A type of the annex has a base, a width and, where it extends a format, an `x` behind that: `_Float32x`. A constant has the same behind its digits, `1.0f32x`.
-/

namespace IsoC

/-- What stands behind `_Float` or `_Decimal`, or as the suffix of a constant: `64x`. -/
structure Further where
  isDecimal : Bool
  width : Nat
  isExtended : Bool
deriving DecidableEq, Repr

namespace Further

/-- A width as anybody writes a number, and perhaps an `x`. -/
def read (isDecimal : Bool) (text : List Char) : Option Further :=
  let (digits, rest) := text.span Char.isDigit
  if digits.isEmpty || digits.head? = some '0' || (rest ≠ [] && rest ≠ ['x']) then none
  else some { isDecimal, width := digits.foldl (fun n c => 10 * n + (c.toNat - 48)) 0, isExtended := rest = ['x'] }

/-- Whether the annex has a keyword for it (C23 H.5.1p1/2 to H.5.1p1/8). `_Decimal32`, `_Decimal64` and `_Decimal128` are keywords without it. -/
def hasKeyword (own : Further) : Bool :=
  match own.isDecimal, own.isExtended with
  | false, false => [16, 32, 64].contains own.width || (128 ≤ own.width && own.width % 32 = 0)
  | false, true => [32, 64, 128].contains own.width
  | true, false => own.width = 96 || (128 < own.width && own.width % 32 = 0)
  | true, true => [64, 128].contains own.width

/-- The type that it says: `_FloatN`, `_FloatNx`, `_DecimalN` or `_DecimalNx` (C23 H.5.2p5/1 to H.5.2p5/4). Three of these are the decimal types that C has without the annex. -/
def type (own : Further) : FloatingType :=
  match own.isDecimal, own.isExtended, own.width with
  | true, false, 32 => .decimal32
  | true, false, 64 => .decimal64
  | true, false, 128 => .decimal128
  | true, false, width => .decimalInterchange width
  | true, true, width => .decimalExtended width
  | false, false, width => .interchange width
  | false, true, width => .extended width

/-- That type, where an implementation provides it. -/
def type? (own : Further) (profile : Profile) : Option FloatingType :=
  let floating := profile.floating
  let isThere := floating.further.contains own.type || (floating.hasDecimal && [.decimal32, .decimal64, .decimal128].contains own.type)
  if isThere then some own.type else none

/-- Whether an implementation has its keyword and its suffixes: where the annex holds, those for all types, whichever of these there are (C23 H.5.1p1/1, H.5.2p2/1). One without it can have some of the types all the same, as GCC has, and then
what belongs to these. -/
def isOffered (own : Further) (profile : Profile) : Bool := profile.floating.hasAnnexH || profile.floating.further.contains own.type

end Further

/-- What a keyword of the annex says (C23 H.5.1p1/1). -/
def furtherName? (text : String) : Option Further :=
  let found := if text.startsWith "_Float" then Further.read false (text.toList.drop 6) else if text.startsWith "_Decimal" then Further.read true (text.toList.drop 8) else none
  found.filter (·.hasKeyword)

/-- Whether a name is such a keyword (C23 H.5.1p1/1). -/
def isFurther (profile : Profile) (text : String) : Bool := (furtherName? text).any (·.isOffered profile)

/-- A floating suffix of the annex: `f` or `d`, as a small or a capital letter, in front of a width, and an `x` that is always small (C23 H.5.2p2/1). -/
def furtherSuffix? (suffix : String) : Option Further :=
  match suffix.toList with
  | c :: rest => if c = 'f' || c = 'F' then Further.read false rest else if c = 'd' || c = 'D' then Further.read true rest else none
  | [] => none

/-- The digits of a constant and such a suffix behind them (C23 H.5.2p2/1). In a hexadecimal one the letters are digits, too, up to its exponent. -/
def furtherSuffixAt? (text : String) : Option (String × Further) :=
  let characters := text.toList
  let isHexadecimal := text.startsWith "0x" || text.startsWith "0X"
  let first := if isHexadecimal then (characters.findIdx? fun c => c = 'p' || c = 'P').getD characters.length else 0
  let ends := (List.range characters.length).filter fun i => first < i && ['f', 'F', 'd', 'D'].contains (characters.getD i ' ')
  ends.findSome? fun i => (furtherSuffix? (String.ofList (characters.drop i))).map fun own => (String.ofList (characters.take i), own)

end IsoC
