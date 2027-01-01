import Fonts.Cff.Test

/-!
# What is refused of a CFF font, in the kernel

One charstring or more for each reason why a glyph has no outline, and for each limit: those of the standard and those of this library.
-/

namespace Fonts.Cff.LimitTest

open Fonts.FileTest Fonts.Cff.Test

/-- Why there is no glyph with this charstring. -/
def refused (charString : List UInt8) (top : List UInt8 := []) (options : OutlineOptions := {}) : Option Fault :=
  fault (glyphAt (cff [[14], charString] top) #[] 1 options)

/-- spec 064 FR10: a part of the standard that is not written says its section, and a limit its name. -/
theorem parts_and_limits :
    refused triangle [n 1, 12, 5] = none ∧
    fault (do (← Font.ofFile (cff [[14], triangle] [n 1, 12, 5])).path #[] 1 10) = some (.broken "a PaintType other than 0 and 2") ∧
    refused triangle [n 0, 12, 20] = some (.broken "a synthetic font whose base is synthetic or has CIDs") ∧
    refused triangle [] { mostOperators := 7 } = none ∧
    refused triangle [] { mostOperators := 6 } = some (.limit "operators of a charstring") := by
  decide +kernel

/-- A table with this charstring alone, and nothing else. -/
def alone (cff2 : Bool) (charString : List UInt8) : Table := {
  (default : Table) with
  -- an empty Private DICT, which CFF2 has to have
  cff2, select := .one, top := [(18, #[0, 0])]
  charStrings := {
    bytes := window (words [1, charString.length + 1] ++ charString), count := 1, offsetSize := 2, offsets := 0, base := 3 } }

/-- spec 064 FR2: the points of a charstring whose numbers have fractions. FreeType and skrifa cut each to a whole unit: 20¼ to 20, -20¼ to -21, and 30.9999 to 31, since a 64th of it is rounded before. -/
theorem whole_points_of_charstrings :
    let charString : List UInt8 := [255, 0, 20, 0x40, 0, 255, 0xFF, 0xEB, 0xC0, 0, 21, 255, 0, 10, 0xBF, 0xFA, n 3, 5]
    let at_ (rounding : Rounding) := (exactOutline { alone true charString with rounding } 1000 0 100).toOption.map fun o => o.points.toList.map fun p => (p.x, p.y)
    at_ .exact = some [(81 / 4, -81 / 4), (81 / 4 + 10 + 0xBFFA / 65536, -69 / 4)] ∧
    at_ .freeType = some [(20, -21), (31, -18)] ∧ at_ .skrifa = at_ .freeType ∧ Rounding.skrifa.coordinate (4093 / 4096) = 0 ∧
    Rounding.freeType.coordinate (-2049 / 2048) = -2 ∧ Rounding.freeType.coordinate (-4097 / 4096) = -1 ∧ Rounding.freeType.coordinate (-1) = -1 ∧ Rounding.freeType.coordinate (2047 / 2048) = 1 := by
  decide +kernel

/-- spec 064 FR2: what a charstring counts, in engines: a product and a quotient are the nearest number of 16 bits behind the point, halves away from 0, and a sum has 32 bits. The root of 30 is 358,955.45/65536: FreeType
has the nearest number, and skrifa one more, for its steps end above it. -/
theorem counted_numbers_of_engines :
    (Rounding.freeType.fixed (1 / 131072), Rounding.skrifa.fixed (-1 / 131072), Rounding.exact.fixed (1 / 3)) = ((1 : Rat) / 65536, (-1 : Rat) / 65536, (1 : Rat) / 3) ∧
    Rounding.freeType.fixed 40000 = -25536 ∧ Rounding.freeType.fixed (-32768) = -32768 ∧
    (rootOf .freeType 30 * 65536, rootOf .skrifa 30 * 65536, rootOf .exact 30 * 65536) = (358955, 358956, 358955) ∧
    (rootOf .freeType (3 / 65536) * 65536, rootOf .skrifa (3 / 65536) * 65536) = (443, 444) ∧
    (rootOf .freeType 4, rootOf .skrifa 4, rootOf .freeType 0, rootOf .skrifa 0) = (2, 2, 0, 0) := by
  decide +kernel

/-- spec 064 FR2: so a line by `1 3 div 300 mul` is 100 units long, and 99 in an engine, which has 99.9985 and cuts that. -/
theorem lines_of_counted_numbers :
    let along (rounding : Rounding) :=
      (exactOutline { alone false [n 0, n 0, 21, n 1, n 3, 12, 12, 28, 1, 44, 12, 24, n 1, 5, 14] with rounding } 1000 0 100).toOption.bind fun o => (o.points[1]?).map fun p => (p.x, p.y)
    along .exact = some (100, 1) ∧ along .freeType = some (99, 1) ∧ along .skrifa = some (99, 1) := by
  decide +kernel

/-- spec 064 FR3: each delta that `blend` adds is the nearest number of 16 bits behind the point in an engine, halves away from 0. -/
theorem blended_numbers_of_engines :
    let third : Rat := 21845 / 65536
    let of (rounding : Rounding) := ((blendWithin 200 #[third, third] #[3, 1 / 2, 1 / 2, 1] rounding).toOption, (blendWithin 200 #[third] #[0, -1 / 2, 1] rounding).toOption)
    of .exact = (some #[3 + 21845 / 65536], some #[-21845 / 131072]) ∧ of .freeType = (some #[3 + 21846 / 65536], some #[-10923 / 65536]) ∧ of .skrifa = of .freeType := by
  decide +kernel

/-- spec 064 FR10: how many digits a decimal number has, its exponent and its value have the same limit: `1E1000000000` has 7 bytes. -/
theorem lengths_of_decimals :
    let limit := some (Fault.limit "digits of a number")
    fault (real false [0x1B, 0x10, 0, 0, 0, 0, 0xFF]) = limit ∧ fault (real true [0x1C, 0x10, 0, 0, 0, 0, 0xFF]) = limit ∧
    -- `0E1000000000` and `0E-1000000000`
    fault (real false [0x0B, 0x10, 0, 0, 0, 0, 0xFF]) = limit ∧ fault (real true [0x0C, 0x10, 0, 0, 0, 0, 0xFF]) = limit ∧
    -- `1E300` and `1E400`, and two digits and three
    (real true [0x1B, 0x30, 0x0F]).toOption.isSome ∧ fault (real true [0x1B, 0x40, 0x0F]) = limit ∧
    (Dict.readReal false (window [0x00, 0xFF]) 0 2).toOption = some (0, 2) ∧ fault (Dict.readReal false (window [0x00, 0x0F]) 0 2) = limit ∧
    refused triangle [30, 0x1B, 0x40, 0x0F, 2] = limit ∧ refused triangle [30, 0x1B, 0x40, 0x0F, 2] { mostBits := 2000 } = none := by
  decide +kernel

/-- spec 064 FR10: CFF2 has no limit for stems, so each mask can have thousands of bytes. All masks have as many as there can be
operators: these are 72 with the end, and the masks have 90 bytes. -/
theorem lengths_of_masks :
    let glyph : List UInt8 := List.replicate 40 (n 1) ++ [18] ++ (List.replicate 30 [19, 0xFF, 0xFF, 0xF0]).flatten
    let get (most : Nat) := glyphSteps (alone true glyph) 0 most
    (get 90).toOption.isSome ∧ fault (get 89) = some (.limit "operators of a charstring") := by
  decide +kernel

/-- spec 064 FR2, FR10: the limits of Adobe #5177, Appendix B: 96 stems and 32 places of the transient array. `blend` needs a store. -/
theorem limits_of_the_standard :
    let refused (cff2 : Bool) (charString : List UInt8) := fault (glyphSteps (alone cff2 charString) 0 200)
    let stems (count : Nat) : List UInt8 := List.replicate (2 * count) (n 1) ++ [1]
    refused false (stems 24 ++ stems 24 ++ stems 24 ++ stems 24 ++ [14]) = none ∧
    refused false (stems 24 ++ stems 24 ++ stems 24 ++ stems 24 ++ stems 1 ++ [14]) = some (.broken "too many stems") ∧
    refused false [n 7, n 31, 12, 20, n 31, 12, 21, 22, 14] = none ∧
    (∀ place ∈ [32, -1], refused false [n 7, n place, 12, 20, 14] = some (.broken "a place that is not in the transient array")) ∧
    refused true [n 5, n 0, 16, 22] = some (.broken "a blend without variations") := by
  decide +kernel

/-- spec 064 FR2, FR10: a charstring has at most 65,535 bytes (Adobe #5177, Appendix B). -/
def longest_charstring : Bool :=
  let bytes (count : Nat) : List UInt8 := [n 0, 22, 14] ++ List.replicate (count - 3) 0
  let table (count : Nat) : Table := {
    (default : Table) with
    select := .one
    charStrings := {
      bytes := window (long 1 ++ long (count + 1) ++ bytes count), count := 1, offsetSize := 4, offsets := 0, base := 7 } }
  let get (count : Nat) := glyphSteps (table count) 0 100
  decide ((get 65535).toOption.isSome = true ∧ fault (get 65536) = some (.broken "a charstring that is too long"))

#guard longest_charstring

end Fonts.Cff.LimitTest
