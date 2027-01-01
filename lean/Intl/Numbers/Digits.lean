import Intl.Numbers.Pattern

/-!
# Digits by a pattern

What the numeric part of a pattern says (UTS #35 Part 3, `#Number_Patterns`): how many digits an integer and a fraction have at least and at most, where the separators stand, and how a number in scientific notation
is written (`#sci`). A number is a decimal here, digits and how many of them stand behind the point, so every result is exact.
-/

namespace Intl.Numbers

/-- What a pattern says of digits. -/
structure Digits where
  /-- The fewest digits before the point, and the most where that is said, as only a scientific pattern does. -/
  leastInteger : Nat
  mostInteger : Option Nat := none
  leastFraction : Nat
  mostFraction : Nat
  grouping : Option Grouping := none
deriving DecidableEq, Repr, Inhabited

def countOf (c : Char) (cs : List Char) : Nat := (cs.filter (· == c)).length

/-- `#,##0.0#`: a `0` is a digit that is always there, and a `#` one that is there when it is needed. -/
def Subpattern.digits (p : Subpattern) : Digits :=
  let integer := p.number.takeWhile (· != '.')
  let fraction := (p.number.dropWhile (· != '.')).drop 1
  { leastInteger := countOf '0' integer, leastFraction := countOf '0' fraction, mostFraction := countOf '0' fraction + countOf '#' fraction, grouping := p.grouping }

/-- Digits that a locale writes a number with, from 0 to 9, and its separators. -/
structure DigitSigns where
  digit : Nat → String
  decimal : String
  group : String

/-- A decimal rounded to so many digits behind its point, half to even, as `#Formatting` has it. ECMA-402 has nine ways to round, and rounds before it asks for a pattern. -/
def roundTo (most : Nat) (digits scale : Nat) : Nat × Nat :=
  if scale ≤ most then (digits, scale)
  else
    let unit := tenTo (scale - most)
    let (q, r) := (digits / unit, digits % unit)
    (if 2 * r < unit then q else if unit < 2 * r then q + 1 else if q % 2 == 0 then q else q + 1, most)

/-- The digits of a number, each as a number from 0 to 9, with zeros in front up to a length. -/
def digitsWith (least n : Nat) : List Nat :=
  let own := if n == 0 then [] else (Nat.toDigits 10 n).map fun c => c.toNat - 48
  List.replicate (least - own.length) 0 ++ own

/-- A number that is not negative, written as a pattern says (`#Formatting`). A fraction has its digits up to the last one that is not 0, and at least as many as the pattern asks for. `least` is the locale's
`minimumGroupingDigits`. -/
def Digits.write (d : Digits) (signs : DigitSigns) (least : Nat) (digits scale : Nat) : String :=
  let (digits, scale) := roundTo d.mostFraction digits scale
  let integer := digitsWith d.leastInteger (digits / tenTo scale)
  -- Only the last digits are there where a pattern says how many there are at most.
  let integer := match d.mostInteger with
    | some most => integer.drop (integer.length - most)
    | none => integer
  let fraction := digitsWith scale (digits % tenTo scale)
  let fraction := fraction.take (max d.leastFraction ((fraction.reverse.dropWhile (· == 0)).length))
  let fraction := fraction ++ List.replicate (d.leastFraction - fraction.length) 0
  let write (ds : List Nat) : String := String.join (ds.map signs.digit)
  let groups := match d.grouping with
    | some g => g.split least integer
    | none => [integer]
  signs.group.intercalate (groups.map write) ++ if fraction.isEmpty then "" else signs.decimal ++ write fraction

/-! ## Scientific notation (`#sci`) -/

/-- What a scientific pattern says: its mantissa, how many digits the exponent has at least, whether a positive one has a sign, and what stands around the number, as in `0.###E0 m/s`. -/
structure Scientific where
  before : List Piece := []
  mantissa : List Char
  leastExponent : Nat
  hasPlus : Bool
  after : List Piece := []
deriving DecidableEq, Repr, Inhabited

/-- `#0.###E+00` -/
def Scientific.read (s : String) : Option Scientific :=
  let all := readQuotes false s.toList
  let mantissa := (all.dropWhile fun c => !isOfNumber c).takeWhile isOfNumber
  match (all.dropWhile fun c => !isOfNumber c).dropWhile isOfNumber with
  | ('E', false) :: exponent =>
    let hasPlus := exponent.head? == some ('+', false)
    let exponent := if hasPlus then exponent.drop 1 else exponent
    let digits := exponent.takeWhile (· == ('0', false))
    if mantissa.isEmpty || digits.isEmpty || mantissa.any (·.1 == ',') then none
    else some { before := readPieces (all.takeWhile fun c => !isOfNumber c), mantissa := mantissa.map (·.1), leastExponent := digits.length, hasPlus, after := readPieces (exponent.drop digits.length) }
  | _ => none

/-- The most significant digits that a mantissa has; `none` where there is no limit. -/
def Scientific.mostSignificant (p : Scientific) : Option Nat :=
  let integer := p.mantissa.takeWhile (· != '.')
  let fraction := (p.mantissa.dropWhile (· != '.')).drop 1
  if p.mantissa.contains '.' then
    if p.mantissa.contains '0' then some (countOf '0' integer + fraction.length) else some (1 + countOf '#' fraction)
  else if p.mantissa.contains '0' then some (countOf '0' integer) else none

/-- How the exponent of a number is chosen: with more places before the point than it needs, it is a multiple of their number, and else the first digits that a mantissa always has stand before the point. -/
def Scientific.exponentFor (p : Scientific) (magnitude : Int) : Int :=
  let integer := p.mantissa.takeWhile (· != '.')
  let (all, least) := (integer.length, countOf '0' integer)
  if least < all && 1 < all then (magnitude.fdiv all) * all else magnitude - (max least 1 - 1 : Nat)

/-! ## Laws -/

/-- spec 017 FR17: a decimal that has few enough digits behind its point is not rounded. -/
theorem roundTo_of_le {most digits scale : Nat} (h : scale ≤ most) : roundTo most digits scale = (digits, scale) := by simp [roundTo, h]

/-- spec 017 FR17: what is rounded is off by half of the last place at most. -/
theorem roundTo_is_close {most digits scale : Nat} (h : most < scale) :
    2 * digits ≤ 2 * (roundTo most digits scale).1 * tenTo (scale - most) + tenTo (scale - most) ∧
      2 * (roundTo most digits scale).1 * tenTo (scale - most) ≤ 2 * digits + tenTo (scale - most) := by
  have hn : ¬ scale ≤ most := by omega
  have hu : 0 < tenTo (scale - most) := Nat.pow_pos (by decide)
  have hd := Nat.div_add_mod digits (tenTo (scale - most))
  have hr := Nat.mod_lt digits hu
  simp only [roundTo, hn, ↓reduceIte]
  generalize tenTo (scale - most) = unit at *
  generalize hq : digits / unit = q at *
  generalize digits % unit = r at *
  have e : 2 * q * unit = 2 * (unit * q) := by rw [Nat.mul_assoc, Nat.mul_comm q]
  have e' : 2 * (q + 1) * unit = 2 * (unit * q) + 2 * unit := by rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_comm q]; omega
  split
  · rw [e]; omega
  · split
    · rw [e']; omega
    · split
      · rw [e]; omega
      · rw [e']; omega

end Intl.Numbers
