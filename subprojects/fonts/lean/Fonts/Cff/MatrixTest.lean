import Fonts.Cff.Test

/-!
# FontMatrix, in the Top DICT and in Font DICTs
-/

namespace Fonts.Cff.Test

open Fonts.FileTest

/-- A CIDFont (Adobe #5176 §18) of three glyphs, each with a Font DICT of its own and all with the line from (0, 0) to
(10, 20). `top` and `fonts` are the numbers of their matrices, each as the bytes of a DICT, and none where there is
nothing. -/
def matrices (unitsPerEm : Int) (top : List UInt8) (fonts : List (List UInt8)) : ByteArray :=
  let matrix (numbers : List UInt8) : List UInt8 := if numbers.isEmpty then [] else numbers ++ [12, 7]
  let offset (n : Nat) : List UInt8 := 28 :: words [n]
  let dict (charStrings fdArray fdSelect charset : Nat) : List UInt8 :=
    [n 0, n 0, n 0, 12, 30] ++ matrix top ++ offset charStrings ++ [17] ++ offset fdArray ++ [12, 36] ++
      offset fdSelect ++ [12, 37] ++ offset charset ++ [15]
  let before (d : List UInt8) := [1, 0, 4, 1] ++ index [[0x41]] ++ index [d] ++ index [] ++ index []
  let charStrings := index (List.replicate 3 [n 0, 22, n 10, n 20, 5, 14])
  let fdArray := index (fonts.map matrix)
  let start := (before (dict 0 0 0 0)).length
  let select := start + charStrings.length + fdArray.length
  fontFile (Tag.of "OTTO").code [
    ("CFF ", before (dict start (start + charStrings.length) select (select + 4)) ++ charStrings ++ fdArray ++
      [0, 0, 1, 2] ++ [0] ++ words [1, 2]),
    ("head", headTable unitsPerEm 10),
    ("maxp", words [0, 0x5000, 3])]

def twoThousandth : List UInt8 := [30, 0xA0, 0x00, 0x5F]

def slanted : List UInt8 := thousandth ++ [n 0] ++ twoThousandth ++ thousandth ++ twoThousandth ++ [n 0]
def small : List UInt8 := twoThousandth ++ [n 0, n 0] ++ twoThousandth ++ [n 0, n 0]
def usual : List UInt8 := thousandth ++ [n 0, n 0] ++ thousandth ++ [n 0, n 0]

/-- spec 064 FR2: a FontMatrix goes from the units of charstrings to ems, and `unitsPerEm` from there to units of the font. A Font
DICT can have one for its glyphs alone. -/
theorem matrices_of_font_dicts :
    ends (matrices 1000 [] [[], slanted, small]) = [some (10, 20), some (20.5, 20), some (5, 10)] ∧
    ends (matrices 2000 [] [[], slanted, small]) = [some (10, 20), some (41, 40), some (10, 20)] := by
  decide +kernel

/-- spec 064 FR2: the scale of a matrix in the Top DICT alone is that of `unitsPerEm`, also when it says another one. With one in the
Font DICT the two count together, as they are: 1000 units are not 1500. -/
theorem matrices_of_top_dicts :
    ends (matrices 1000 usual [[], one, one]) = [some (10, 20), some (10, 20), some (10, 20)] ∧
    ends (matrices 1500 usual [[], one, one]) = [some (10, 20), some (15, 30), some (15, 30)] := by
  decide +kernel

/-- spec 064 FR2: a matrix in the Top DICT that leaves an em an em says nothing about units, and those of the Font DICTs do. -/
theorem matrices_of_both :
    ends (matrices 1000 one [usual, slanted, small]) = [some (10, 20), some (20.5, 20), some (5, 10)] := by
  decide +kernel

/-- A matrix that does nothing but scale both axes, by decimal numbers after their first bytes. -/
def scales (across up : List UInt8) : List UInt8 := 30 :: across ++ [n 0, n 0] ++ 30 :: up ++ [n 0, n 0]

/-- spec 064 FR2: only what the two matrices do together counts, and not which part of the scale is in which: 0.01 and 0.1, 2 and
0.0005, 0.1 and 0.01 are a thousandth each. The one of the Font DICT comes first: its offset is scaled by the other one, and what
the other one moves is not. -/
theorem products_of_matrices :
    let hundredth : List UInt8 := [0xA0, 0x1F]
    let tenth : List UInt8 := [0xA1, 0xFF]
    ends (matrices 1000 (scales hundredth hundredth) [scales tenth tenth, scales tenth tenth, scales tenth hundredth]) =
      [some (10, 20), some (10, 20), some (10, 2)] ∧
    ends (matrices 1000 ([n 2, n 0, n 0, n 2, n 0, n 0]) [small, small, small]) = List.replicate 3 (some (10, 20)) ∧
    ends (matrices 1000 (usual.take 10 ++ [n 1, n 0]) [[n 1, n 0, n 0, n 1, n 0, n 5], one, one]) =
      [some (1010, 25), some (1010, 20), some (1010, 20)] := by
  decide +kernel

/-! ## In engines -/

/-- A decimal number as a DICT has it (§4): `c` stands for a power of ten below 0. -/
def decimal (text : String) : List UInt8 :=
  let nibble (c : Char) : Nat := if c = '-' then 14 else if c = '.' then 10 else if c = 'c' then 12 else c.toNat - 48
  let all := text.toList.map nibble ++ [15]
  let rec pairs : List Nat → List UInt8
    | a :: b :: rest => .ofNat (16 * a + b) :: pairs rest
    | [a] => [.ofNat (16 * a + 15)]
    | [] => []
  30 :: pairs all

/-- What an engine makes of one matrix in the Top DICT, one in the Font DICT, or both, in a font of 1,000 units: its coefficients in 1/65536 with its offset in units, how many of its units an em has, and by how much
these are larger than the units of the font. -/
def scaled (rounding : Rounding) (top sub : List String) : Option (List Rat × Int × Rat) :=
  let read : Read (Option (ScaledMatrix × Rat)) := do
    let f ← Font.ofFile (matrices 1000 (top.flatMap decimal) [sub.flatMap decimal, [], []])
    let some t ← f.cff? #[] | throw "no CFF"
    { t with rounding }.scaledMatrix? 1000 0
  (read.toOption.bind id).map fun ({ matrix := { a, b, c, d, tx, ty }, units }, scale) => ([a, b, c, d, tx, ty], units, scale)

/-- spec 064 FR2: FreeType and skrifa have the same numbers of 16 bits behind the point for a matrix, the same units to an em, and not the same idea of what these are beside the units of the font. These are FreeType's
own numbers, which a few lines in its `cffobjs.c` printed. It cuts an offset once more in each Font DICT, so -0.1 of an em is one unit. -/
theorem matrices_of_engines :
    let slanted := ["0.001516", "0", "0.000668", "-0.002", "0", "0"]
    let moved := ["0.00048828125", "0", "0.0001", "0.00048828125", "0.05", "-0.1"]
    let turned := ["0", "0.001", "-0.001", "0", "0", "0"]
    scaled .freeType slanted [] = some ([49677, 0, 21889, -65536, 0, 0], 500, 1) ∧ scaled .skrifa slanted [] = some ([49677, 0, 21889, -65536, 0, 0], 500, 2) ∧
    scaled .freeType moved [] = some ([65536, 0, 13517, 65536, 0, -1], 2048, 1) ∧ scaled .skrifa moved [] = some ([65536, 0, 13517, 65536, 102, -205], 2048, 1000 / 2048) ∧
    scaled .freeType turned [] = some ([0, 65536, -65536, 0, 0, 0], 1000, 1) ∧
    -- of a number with more than five digits some are lost, and more so of a smaller one
    scaled .freeType [] ["1.234567c3", "0", "0.987654321c3", "0.001", "0", "0"] = some ([80909, 0, 64727, 65536, 0, 0], 1000, 1) ∧
    scaled .freeType ["0.0000345678", "0", "0", "0.00004", "0", "0"] [] = some ([56636, 0, 0, 65536, 0, 0], 25000, 1) ∧
    -- without one of their own they ask for nothing
    scaled .freeType [] [] = none ∧ scaled .skrifa [] [] = none := by
  decide +kernel

/-- spec 064 FR2: with two matrices the units of both are counted together, less the smaller ones. So two that scale leave few digits, and the offset of the one in the Top DICT is lost in both engines. -/
theorem two_matrices_of_engines :
    let usual := ["0.001", "0", "0", "0.001", "0", "0"]
    let one := ["1", "0", "0", "1", "0", "0"]
    scaled .freeType ["1", "0", "0.25", "1", "0", "0"] ["0.001", "0", "0", "0.001", "0.3", "-0.2"] = some ([65536, 0, 16409, 65536, 250, -201], 1001, 1 / 1001) ∧
    scaled .skrifa ["1", "0", "0.25", "1", "0", "0"] ["0.001", "0", "0", "0.001", "0.3", "-0.2"] = some ([65536, 0, 16409, 65536, 250, -201], 1001, 1000 / 1001) ∧
    scaled .freeType ["0.001", "0", "0.0002", "0.001", "0.05", "0.1"] one = some ([65536, 0, 13107, 65536, 0, 0], 1001, 1) ∧
    scaled .freeType usual ["0.0005", "0", "0", "0.0005", "0", "0"] = some ([65536, 0, 0, 65536, 0, 0], 1998049, 1000 / 1998049) := by
  decide +kernel

/-- spec 064 FR2: a matrix that makes nearly a line of everything is none for skrifa. For FreeType it does nothing, in units of an em each: a thousand times too large in a Font DICT. So is one whose numbers are too far
from each other. One that enlarges leaves no units at all. -/
theorem matrices_that_engines_refuse :
    let flat := ["0.001", "0", "0", "0.00002", "0", "0"]
    let one : List Rat := [65536, 0, 0, 65536, 0, 0]
    scaled .freeType flat [] = some (one, 1, 1) ∧ scaled .freeType [] flat = some (one, 1, 1000) ∧ scaled .skrifa flat [] = none ∧ scaled .skrifa [] flat = none ∧
    scaled .skrifa [] ["0.001", "0", "0", "0.001", "0.00000000000001", "0"] = none ∧
    scaled .freeType ["1.4", "0.2", "0", "-2.7", "0", "0"] [] = some ([33982, 4855, 0, -65536, 0, 0], 0, 1) := by
  decide +kernel

/-- spec 064 FR2: a glyph in a Font DICT that is not there has no outline, and the others do. -/
theorem font_dicts_that_are_not_there :
    fault (glyphAt (matrices 1000 [] [one, one]) #[] 2) = some (.broken "a glyph in a Font DICT that is not there") ∧
    fault (glyphAt (matrices 1000 [] [one, one]) #[] 1) = none := by
  decide +kernel

end Fonts.Cff.Test
