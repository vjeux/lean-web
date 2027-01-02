import IsoC.Headers.Own
import IsoC.Profile.Least
import IsoC.Profile.Whole

/-!
# What the text asks of an implementation

C23 leaves much to an implementation, but not all: the least values of its limits, the types that it has to have with others, and the formats of some. `Profile.faults` names each place that a profile breaks. A profile without any can be a
conforming one (C23 4p7), as far as this is decided by what a profile says.
-/

namespace IsoC

/-- The places of the text that a profile breaks. -/
def Profile.faults (profile : Profile) : List Place :=
  let (integers, floating) := (profile.integers, profile.floating)
  let width (type : IntegerType) : Nat := integers.width type
  let asks (clause : String) (paragraph : Nat) (holds : Bool) : List Place := if holds then [] else [⟨clause, paragraph⟩]
  let has (type : FloatingType) : Bool := floating.further.contains type
  let isAtLeast (format : Floating.Format) (precision : Nat) (greatest : Int) : Bool := precision ≤ format.precision && greatest ≤ format.greatest && format.least = 3 - format.greatest
  let atMost (format : Floating.Format) (c : Nat) (q : Int) (digits : Nat) : Bool :=
    -- Whether c·bᵠ isn't greater than 10⁻ᵈⁱᵍⁱᵗˢ.
    let (numerator, denominator) := Floating.fraction format.base c q
    numerator * 10 ^ digits ≤ denominator
  let characteristics (format : Floating.Format) (epsilon digits least10 greatest10 : Nat) : Bool :=
    let (b, p) := (format.base, format.precision)
    -- C23 5.3.5.3.3p31/1, 5.3.5.3.3p32/1, 5.3.5.3.3p33/1: FLT_DIG and the like, the exponents, FLT_MAX, FLT_EPSILON and FLT_MIN.
    digits ≤ (if b = 10 then p else (Headers.logarithm 10 (b ^ (p - 1)) 1).toNat) && atMost format (b ^ (p - 1)) format.leastQuantum least10
      && (let (numerator, denominator) := Floating.fraction b (b ^ p - 1) format.greatestQuantum; 10 ^ greatest10 * denominator ≤ numerator) && atMost format 1 (1 - p) epsilon
  -- C23 5.3.5.2p1/1 to 5.3.5.2p1/23: how much of a name counts, how deep files and everything else can be nested, and how great an object can be. Of all else in that list there can be any number here.
  asks "5.3.5.2" 1 (profile.characters.significant.1.all (31 ≤ ·) && profile.characters.significant.2.all (63 ≤ ·) && 15 ≤ profile.translation.depth && 127 ≤ deepest && 32767 ≤ profile.library.mostStorage)
  -- C23 5.3.5.3.2p1/2 to 5.3.5.3.2p1/24
    ++ asks "5.3.5.3.2" 1 (8 ≤ integers.byteBits && 16 ≤ width .short && 16 ≤ width .int && 32 ≤ width .long && 64 ≤ width .longLong && width .unsignedLongLong ≤ integers.mostBits && 1 ≤ profile.characters.longest)
    -- C23 6.2.5p11, 6.3.2.1p1/2: none of them has fewer values than the one before.
    ++ asks "6.3.2.1" 1 (width .signedChar ≤ width .short && width .short ≤ width .int && width .int ≤ width .long && width .long ≤ width .longLong)
    -- C23 5.3.5.3.3p31/1, 5.3.5.3.3p32/1, 5.3.5.3.3p33/1
    ++ asks "5.3.5.3.3" 31 (characteristics floating.float 5 6 37 37 && characteristics floating.double 9 10 37 37 && characteristics floating.longDouble 9 10 37 37)
    -- C23 6.2.5p12/2
    ++ asks "6.2.5" 12 (floating.float.isWithin floating.double && floating.double.isWithin floating.longDouble)
    -- C23 F.2.1p1/1 to F.2.1p1/4: the formats of the standard types with Annex F.
    ++ (if !floating.isIec60559 then [] else asks "F.2.1" 1 (floating.float = .binary32 && floating.double = .binary64 && floating.longDouble.isOfIec60559)
      -- C23 F.3p1/5 to F.3p1/47: the operations round correctly.
      ++ asks "F.3" 1 (floating.accuracy = 0 && floating.conversionAccuracy = 0))
    -- C23 G.1p1/2, G.2p1/1: Annex G has imaginary types and is for an implementation with Annex F.
    ++ asks "G.1" 1 (!floating.hasImaginary || floating.hasComplex)
    ++ (if !floating.hasInterchange then []
      else
        -- C23 H.2.2p4/1, H.2.2p4/2, H.2.3p2/1
        (if !floating.isIec60559 then [] else
          asks "H.2.2" 4 (has (.interchange 32) && has (.interchange 64) && (match floating.longDouble.width? with | some width => width ≤ 64 || has (.interchange width) | none => true))
            -- C23 H.2.4p2/5
            ++ asks "H.2.4" 2 (has (.extended 32)))
          -- C23 H.2.4p2/6, H.2.3p3/1
          ++ (if floating.hasDecimal then asks "H.2.4" 2 (has (.decimalExtended 64)) else [])
          -- C23 H.1p2/2
          ++ asks "H.1" 2 (floating.isIec60559 || floating.hasDecimal)
          -- C23 H.2.2p3/3, H.2.2p3/5
          ++ asks "H.2.2" 3 (floating.interchange.all (fun width => (Floating.Format.binary width).isSome) && floating.decimalInterchange.all fun width => (Floating.Format.decimal width).isSome)
          -- C23 H.2.4p1/5 to H.2.4p1/8
          ++ asks "H.2.4" 1 ((floating.extended.all fun width => match width with
              | 32 => isAtLeast (floating.extendedFormat width) 32 1024
              | 64 => isAtLeast (floating.extendedFormat width) 64 16384
              | 128 => isAtLeast (floating.extendedFormat width) 128 65536
              | _ => false)
            && floating.decimalExtended.all fun width => match width with
              | 64 => isAtLeast (floating.decimalExtendedFormat width) 22 6145
              | 128 => isAtLeast (floating.decimalExtendedFormat width) 40 24577
              | _ => false)
          -- C23 H.2.4p2/2, H.2.4p2/3: each one has all values of the one before.
          ++ asks "H.2.4" 2 ((floating.extendedFormat 32).isWithin (floating.extendedFormat 64) && (floating.extendedFormat 64).isWithin (floating.extendedFormat 128)
            && (floating.decimalExtendedFormat 64).isWithin (floating.decimalExtendedFormat 128)))

/-- The three profiles break nothing. -/
theorem Profile.have_no_faults : Profile.gcc.faults = [] ∧ Profile.whole.faults = [] ∧ Profile.least.faults = [] := by decide +kernel

end IsoC
