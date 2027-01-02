import IsoC.Conversions

/-!
# The names that Annex H adds

C23 H.5 and H.7: keywords for its types and suffixes for constants of these. Each has a base, a width and perhaps an `x` behind that, and an implementation has some of them.
-/

namespace IsoC

/-- What such a name or suffix says: `_Decimal64x` and `d64x` are decimal, have the width 64 and are for an extended type. -/
structure Further where
  isDecimal : Bool
  width : Nat
  isExtended : Bool
deriving DecidableEq, Repr

namespace Further

/-- A width, which begins with no zero, and a small `x` or nothing behind it. -/
def behind (isDecimal : Bool) (characters : List Char) : Option Further :=
  let digits := characters.takeWhile Char.isDigit
  let width := digits.foldl (fun n c => 10 * n + (c.toNat - 48)) 0
  if digits.isEmpty || digits.head? = some '0' then none
  else match characters.drop digits.length with
    | [] => some ⟨isDecimal, width, false⟩
    | ['x'] => some ⟨isDecimal, width, true⟩
    | _ => none

/-- Whether the annex has a keyword for it (C23 H.5.1p1/2 to H.5.1p1/8). `_Decimal32`, `_Decimal64` and `_Decimal128` are keywords of 6.4.2 already (C23 H.7p1/2 to H.7p1/8, H.7p3/1 to H.7p3/8). -/
def hasKeyword (own : Further) : Bool :=
  match own.isDecimal, own.isExtended with
  | false, false => [16, 32, 64].contains own.width || (128 ≤ own.width && own.width % 32 = 0)
  | false, true => [32, 64, 128].contains own.width
  | true, false => own.width = 96 || (128 < own.width && own.width % 32 = 0)
  | true, true => [64, 128].contains own.width

/-- `_FloatN`, `_FloatNx`, `_DecimalN` and `_DecimalNx` (C23 H.5.2p5/1 to H.5.2p5/4). -/
def type (own : Further) : FloatingType :=
  match own.isDecimal, own.isExtended, own.width with
  | false, false, width => .interchange width
  | false, true, width => .extended width
  | true, true, width => .decimalExtended width
  | true, false, 32 => .decimal32
  | true, false, 64 => .decimal64
  | true, false, 128 => .decimal128
  | true, false, width => .decimalInterchange width

/-- That type, where an implementation provides it. With `d32`, `d64` and `d128` the annex has suffixes for the three types of clause 6, too. -/
def type? (own : Further) (profile : Profile) : Option FloatingType :=
  let floating := profile.floating
  let isOfClause6 := [FloatingType.decimal32, .decimal64, .decimal128].contains own.type
  if floating.further.contains own.type || (isOfClause6 && floating.hasDecimal && floating.hasAnnexH) then some own.type else none

end Further

/-- What a keyword of the annex says (C23 H.5.1p1/1, H.7p1/1). -/
def furtherName? (text : String) : Option Further :=
  let own := if text.startsWith "_Float" then Further.behind false (text.drop 6).toString.toList
    else if text.startsWith "_Decimal" then Further.behind true (text.drop 8).toString.toList
    else none
  own.filter (·.hasKeyword)

/-- Whether a name is a keyword by this annex: each of them where it holds, and elsewhere those whose type an implementation has all the same. -/
def isFurther (profile : Profile) (text : String) : Bool :=
  (furtherName? text).any fun own => profile.floating.hasAnnexH || (own.type? profile).isSome

/-- What stands in front of a suffix of the annex, and what this says: `fN`, `FN`, `fNx`, `FNx`, `dN`, `DN`, `dNx` or `DNx` (C23 H.5.2p2/1). -/
def furtherSuffixAt? (text : String) : Option (String × Further) :=
  let characters := text.toList
  let count := (characters.reverse.takeWhile fun c => c.isDigit || c = 'x').length
  let (front, rest) := characters.splitAt (characters.length - count)
  match front.reverse with
  | c :: before =>
    if !['f', 'F', 'd', 'D'].contains c then none
    else (Further.behind (c = 'd' || c = 'D') rest).map fun own => (String.ofList before.reverse, own)
  | [] => none

/-- What a suffix says that is one of these, and nothing else. -/
def furtherSuffix? (suffix : String) : Option Further := ((furtherSuffixAt? suffix).filter (·.1 = "")).map (·.2)

end IsoC
