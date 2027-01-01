import Fonts.Interpreter.Scan

/-!
# Tests of the scan converter

Pictures of small outlines: the pixels that each of the rules turns on (`ttch01#the-scan-converter`, `tt_instructions#scantype`). A row is a text, the highest one first, and `#` is a pixel that is on.
-/

namespace Fonts.TrueType.Scan.Test

open Raster

/-- A contour through some points. -/
def through (points : List (Rat × Rat)) : Contour := match points with
  | (x, y) :: rest => { start := ⟨x, y⟩, segments := rest.map fun (x, y) => .line ⟨x, y⟩ }
  | [] => { start := ⟨0, 0⟩, segments := [] }

def box (left bottom right top : Rat) : Contour := through [(left, bottom), (right, bottom), (right, top), (left, top)]

/-- The pixels of an outline from a column and a row on. -/
def picture (outline : Path) (width height : Nat) (dropout? : Option Dropout := none) (left : Int := 0) (bottom : Int := 0) : List String :=
  (convert outline dropout? left bottom width height).toList.reverse.map fun row => String.ofList (row.toList.map fun isOn => if isOn then '#' else '.')

/-- The pictures by rules 1 and 2 alone, and by rules 3, 4, 5 and 6 with them: the numbers 2, 0, 1, 4 and 5 of `SCANTYPE`. -/
def byEach (outline : Path) (width height : Nat) (left : Int := 0) (bottom : Int := 0) : List (List String) := [2, 0, 1, 4, 5].map fun n => picture outline width height (dropout? n) left bottom

/-- spec 064 FR4: rules 1 and 2: a pixel is on when its center is inside of the outline or on it, whichever side of a box it is on, and off when it is a 64th of a pixel beside it. What is inside goes by the number of
times that the outline goes around a place: a contour the other way round makes a hole, one the same way none. -/
def centers_of_pixels : Bool := decide <|
    picture [box (1 / 2) (1 / 2) (5 / 2) (3 / 2)] 4 3 = ["....", "###.", "###."] ∧
    picture [box (33 / 64) (1 / 2) (5 / 2) (3 / 2)] 4 3 = ["....", ".##.", ".##."] ∧ picture [box (1 / 2) (33 / 64) (5 / 2) (3 / 2)] 4 3 = ["....", "###.", "...."] ∧
    picture [box (1 / 2) (1 / 2) (159 / 64) (3 / 2)] 4 3 = ["....", "##..", "##.."] ∧ picture [box (1 / 2) (1 / 2) (5 / 2) (95 / 64)] 4 3 = ["....", "....", "###."] ∧
    picture [box 0 0 4 4, through [(1, 1), (1, 3), (3, 3), (3, 1)]] 4 4 = ["####", "#..#", "#..#", "####"] ∧ picture [box 0 0 4 4, box 1 1 3 3] 4 4 = ["####", "####", "####", "####"] ∧
    picture [box 0 0 1 3, box 2 0 3 3] 3 3 = ["#.#", "#.#", "#.#"] ∧
    -- the diagonal goes through centers, and one that leans the other way
    picture [through [(0, 0), (4, 0), (4, 4)]] 4 4 = ["...#", "..##", ".###", "####"] ∧ picture [through [(0, 4), (0, 0), (4, 0)]] 4 4 = ["#...", "##..", "###.", "####"]

#guard centers_of_pixels

/-- spec 064 FR4: curves are followed: a bow from (0, 0) to (4, 4) takes pixels that its chord does not, and leaves out one that a corner would take. -/
def pixels_below_a_curve : Bool := decide <|
    picture [{ start := ⟨0, 0⟩, segments := [.quad ⟨4, 0⟩ ⟨4, 4⟩, .line ⟨0, 4⟩] }] 4 4 = ["####", "####", "###.", "##.."] ∧
    picture [through [(0, 0), (4, 4), (0, 4)]] 4 4 = ["####", "###.", "##..", "#..."] ∧ picture [box 0 0 4 4] 4 4 = ["####", "####", "####", "####"]

#guard pixels_below_a_curve

/-- spec 064 FR4: a stem that goes through between the centers of two pixels has no pixel by rules 1 and 2. Rule 3 takes the left one, and rule 5 the one that is nearer to its middle, the right one only when that is
beyond the middle of the two; rules 4 and 6 do the same where the stem goes on above and below. -/
def dropouts_of_a_stem : Bool := decide <|
    byEach [box (9 / 8) 0 (11 / 8) 4] 4 4 = [["....", "....", "....", "...."], ["#...", "#...", "#...", "#..."], ["....", "#...", "#...", "...."], [".#..", ".#..", ".#..", ".#.."], ["....", ".#..", ".#..", "...."]] ∧
    byEach [box (5 / 8) (-1) (7 / 8) 2] 3 1 = [["..."], ["#.."], ["#.."], ["#.."], ["#.."]] ∧ byEach [box (7 / 8) (-1) (9 / 8) 2] 3 1 = [["..."], ["#.."], ["#.."], ["#.."], ["#.."]] ∧
    byEach [box (29 / 32) (-1) (9 / 8) 2] 3 1 = [["..."], ["#.."], ["#.."], [".#."], [".#."]] ∧
    -- one of its sides goes through a center, and nothing is missing
    byEach [box (1 / 2) (-1) (3 / 4) 2] 3 1 = List.replicate 5 ["#.."] ∧ byEach [box (5 / 4) (-1) (3 / 2) 2] 3 1 = List.replicate 5 [".#."] ∧
    -- two stems between the same two centers, one on each side of the middle
    byEach [box (5 / 8) (-1) (3 / 4) 2, box (5 / 4) (-1) (11 / 8) 2] 3 1 = [["..."], ["#.."], ["#.."], ["##."], ["##."]]

#guard dropouts_of_a_stem

/-- spec 064 FR4: the same for a bar between two rows: rule 3 takes the lower one, and rule 5 the nearer one. -/
def dropouts_of_a_bar : Bool := decide <|
    byEach [box 0 (9 / 8) 4 (11 / 8)] 4 3 = [["....", "....", "...."], ["....", "....", "####"], ["....", "....", ".##."], ["....", "####", "...."], ["....", ".##.", "...."]] ∧
    byEach [box (-1) (5 / 8) 2 (7 / 8)] 1 3 = [[".", ".", "."], [".", ".", "#"], [".", ".", "#"], [".", ".", "#"], [".", ".", "#"]] ∧ byEach [box (-1) (7 / 8) 2 (9 / 8)] 1 3 = byEach [box (-1) (5 / 8) 2 (7 / 8)] 1 3 ∧
    byEach [box (-1) (29 / 32) 2 (9 / 8)] 1 3 = [[".", ".", "."], [".", ".", "#"], [".", ".", "#"], [".", "#", "."], [".", "#", "."]]

#guard dropouts_of_a_bar

/-- spec 064 FR4: a pixel beside the picture is not in it, and one at its edge is found between it and the one beside it; the picture can begin anywhere. -/
def dropouts_at_the_edges : Bool := decide <|
    byEach [box (-3 / 8) (-1) (-1 / 8) 2] 2 1 = List.replicate 5 [".."] ∧ byEach [box (-1 / 8) (-1) (3 / 8) 2] 2 1 = [[".."], [".."], [".."], ["#."], ["#."]] ∧
    byEach [box (13 / 8) (-1) (15 / 8) 2] 2 1 = [[".."], [".#"], [".#"], [".#"], [".#"]] ∧ byEach [box (17 / 8) (-1) (19 / 8) 2] 2 1 = [[".."], [".#"], [".#"], [".."], [".."]] ∧
    byEach [box (-1) (-3 / 8) 2 (-1 / 8)] 1 2 = List.replicate 5 [".", "."] ∧ byEach [box (-1) (-1 / 8) 2 (3 / 8)] 1 2 = [[".", "."], [".", "."], [".", "."], [".", "#"], [".", "#"]] ∧
    byEach [box (-1) (13 / 8) 2 (15 / 8)] 1 2 = [[".", "."], ["#", "."], ["#", "."], ["#", "."], ["#", "."]] ∧ byEach [box (-1) (17 / 8) 2 (19 / 8)] 1 2 = [[".", "."], ["#", "."], ["#", "."], [".", "."], [".", "."]] ∧
    byEach [box (-15 / 8) (-4) (-13 / 8) 4] 3 2 (-3) (-3) = [["...", "..."], ["#..", "#.."], ["#..", "#.."], [".#.", ".#."], [".#.", ".#."]] ∧
    byEach [box (-4) (-15 / 8) 4 (-13 / 8)] 2 3 (-3) (-3) = [["..", "..", ".."], ["..", "..", "##"], ["..", "..", "##"], ["..", "##", ".."], ["..", "##", ".."]]

#guard dropouts_at_the_edges

/-- spec 064 FR4: a stub: what goes through between two centers and ends before the next row is left out by rules 4 and 6, and so is what comes in from one side and goes back there. What goes around the corner goes on. -/
def stubs_and_corners : Bool := decide <|
    -- a box that touches no line of centers but one, upright and level
    byEach [box (9 / 8) (1 / 4) (11 / 8) (3 / 4)] 3 2 = [["...", "..."], ["...", "#.."], ["...", "..."], ["...", ".#."], ["...", "..."]] ∧
    byEach [box (1 / 4) (9 / 8) (3 / 4) (11 / 8)] 2 3 = [["..", "..", ".."], ["..", "..", "#."], ["..", "..", ".."], ["..", "#.", ".."], ["..", "..", ".."]] ∧
    -- the same beside a stem, with a bar above it beyond the next row, and with one below it
    byEach [box (9 / 8) (1 / 4) (11 / 8) (3 / 4), box (17 / 8) (-3) (19 / 8) 3] 3 1 = [["..."], ["##."], [".#."], [".##"], ["..#"]] ∧
    byEach [box (9 / 8) (1 / 4) (11 / 8) (3 / 4), box (-3) (17 / 8) 9 (19 / 8)] 3 1 = [["..."], ["#.."], ["..."], [".#."], ["..."]] ∧
    byEach [box (9 / 8) (1 / 4) (11 / 8) (3 / 4), box (-3) (-11 / 8) 9 (-9 / 8)] 3 1 = [["..."], ["#.."], ["..."], [".#."], ["..."]] ∧
    -- and one that goes on up and has such a bar below it, and the other way round
    byEach [box (9 / 8) (1 / 4) (11 / 8) 9, box (-3) (-11 / 8) 9 (-9 / 8)] 3 1 = [["..."], ["#.."], ["..."], [".#."], ["..."]] ∧
    byEach [box (9 / 8) (-9) (11 / 8) (3 / 4), box (-3) (17 / 8) 9 (19 / 8)] 3 1 = [["..."], ["#.."], ["..."], [".#."], ["..."]] ∧
    -- a stem that comes from below and ends between the rows 1 and 2
    byEach [box (9 / 8) (-1) (11 / 8) (7 / 4)] 3 3 = [["...", "...", "..."], ["...", "#..", "#.."], ["...", "...", "#.."], ["...", ".#.", ".#."], ["...", "...", ".#."]] ∧
    -- one that turns right between the rows 1 and 2, and goes through between the centers of column 2 there
    byEach [through [(9 / 8, -1), (11 / 8, -1), (11 / 8, 13 / 8), (4, 13 / 8), (4, 15 / 8), (9 / 8, 15 / 8)]] 3 2 = [["...", "..."], ["###", "#.."], ["###", "#.."], [".##", ".#."], [".##", ".#."]] ∧
    -- one that ends beyond the centers of column 1, and one that turns left and ends beyond those of column 0
    byEach [through [(9 / 8, -1), (11 / 8, -1), (11 / 8, 13 / 8), (2, 13 / 8), (2, 15 / 8), (9 / 8, 15 / 8)]] 3 2 = [["...", "..."], ["##.", "#.."], ["#..", "#.."], [".#.", ".#."], [".#.", ".#."]] ∧
    byEach [through [(9 / 8, -1), (11 / 8, -1), (11 / 8, 15 / 8), (1 / 4, 15 / 8), (1 / 4, 13 / 8), (9 / 8, 13 / 8)]] 3 2 = [["...", "..."], ["#..", "#.."], ["#..", "#.."], ["##.", ".#."], [".#.", ".#."]]

#guard stubs_and_corners

/-- spec 064 FR4: a dropout is none when one of the two pixels is on already, by another part of the glyph, on the left or on the right, and below or above. -/
def dropouts_beside_a_pixel : Bool := decide <|
    let (left, right) := (box (1 / 4) (-1) (3 / 4) 2, box (5 / 4) (-1) (7 / 4) 2)
    byEach [left, box (5 / 4) (-1) (11 / 8) 2] 2 1 = List.replicate 5 ["#."] ∧ byEach [right, box (5 / 8) (-1) (3 / 4) 2] 2 1 = List.replicate 5 [".#"] ∧
    byEach [box (-1) (1 / 4) 2 (3 / 4), box (-1) (5 / 4) 2 (11 / 8)] 1 2 = List.replicate 5 [".", "#"] ∧ byEach [box (-1) (5 / 4) 2 (7 / 4), box (-1) (5 / 8) 2 (3 / 4)] 1 2 = List.replicate 5 ["#", "."]

#guard dropouts_beside_a_pixel

/-- spec 064 FR4: a curve is its 64 chords: the bow y = x (64 - x) / 32 is 1/128 above its chord in the middle of each, at (31.5, 31.992), and the chords of 32 are 3/128 below it there. So a center that the bow has under it by less than
1/128 is off, and one that it has under it by a little more is on. -/
def chords_of_a_curve : Bool := decide <|
    let bow (down : Rat) : Path := [{ start := ⟨0, -down⟩, segments := [.quad ⟨32, 64 - down⟩ ⟨64, -down⟩] }]
    [49 / 100, 48 / 100].map (fun down => convert (bow down) none 31 31 1 1) = [#[#[false]], #[#[true]]]

#guard chords_of_a_curve

/-- spec 064 FR4: a tip that ends on a line of centers is a part of it, from above and from below and from either side; two contours that touch are one part, in whatever order they come, and a hole
between two centers makes two. -/
def tips_and_contours_that_touch : Bool := decide <|
    byEach [through [(9 / 8, 3 / 2), (11 / 8, 5), (7 / 8, 5)]] 2 2 = [["..", ".."], ["#.", ".."], ["..", ".."], [".#", ".."], ["..", ".."]] ∧
    byEach [through [(9 / 8, 3 / 2), (11 / 8, -2), (7 / 8, -2)]] 2 2 = [["..", ".."], ["#.", "#."], ["..", "#."], [".#", ".#"], ["..", ".#"]] ∧
    byEach [through [(3 / 2, 9 / 8), (5, 11 / 8), (5, 7 / 8)]] 2 2 = [["..", ".."], ["..", ".#"], ["..", ".."], [".#", ".."], ["..", ".."]] ∧
    -- a tip at a center, from four sides, which rule 2 takes
    [[(1 / 2, 1 / 2), (1, 3), (0, 3)], [(1 / 2, 1 / 2), (1, -3), (0, -3)], [(1 / 2, 1 / 2), (3, 1), (3, 0)], [(1 / 2, 1 / 2), (-3, 1), (-3, 0)]].map (fun t => picture [through t] 1 1) = List.replicate 4 ["#"] ∧
    -- a stem in two parts, which its middle is the middle of, and two with a gap
    (let (one, two) := (box (5 / 8) (-1) (15 / 16) 2, box (15 / 16) (-1) (11 / 8) 2)
     byEach [one, two] 2 1 = byEach [box (5 / 8) (-1) (11 / 8) 2] 2 1 ∧ byEach [two, one] 2 1 = byEach [one, two] 2 1 ∧ byEach [one, two] 2 1 = [[".."], ["#."], ["#."], ["#."], ["#."]]) ∧
    byEach [box (5 / 8) (-1) (11 / 8) 2, through [(3 / 4, -1), (3 / 4, 2), (5 / 4, 2), (5 / 4, -1)]] 2 1 = [[".."], ["#."], ["#."], ["##"], ["##"]] ∧
    -- one inside of another, whose end is not that of both
    byEach [box (5 / 8) (-1) (11 / 8) 2, box (3 / 4) (-1) (7 / 8) 2] 2 1 = [[".."], ["#."], ["#."], ["#."], ["#."]]

#guard tips_and_contours_that_touch

/-- spec 064 FR4: an edge that lies on a line of centers and is no side of anything there, as of a contour without an area, is on it by rule 2, whichever way it goes. -/
def edges_on_a_line : Bool := decide <|
    picture [through [(1 / 2, 1 / 2), (5 / 2, 1 / 2)]] 4 1 = ["###."] ∧ picture [through [(5 / 2, 1 / 2), (1 / 2, 1 / 2)]] 4 1 = ["###."] ∧ picture [through [(1 / 2, 1 / 2), (1 / 2, 5 / 2)]] 1 4 = [".", "#", "#", "#"] ∧
    picture [through [(1 / 2, 1 / 2), (5 / 2, 5 / 2)]] 3 3 = ["..#", ".#.", "#.."] ∧ picture [through [(3 / 4, 1 / 2), (9 / 4, 1 / 2)]] 4 1 = [".#.."] ∧
    -- between two centers, and the line beside it
    byEach [through [(3 / 4, 1 / 2), (5 / 4, 1 / 2)]] 2 2 = [["..", ".."], ["..", "#."], ["..", ".."], ["..", "#."], ["..", ".."]] ∧ picture [through [(1 / 2, 3 / 4), (5 / 2, 3 / 4)]] 4 1 = ["...."]

#guard edges_on_a_line

/-- The parts of lines at some heights, or of columns. -/
def partsAt (outline : Path) (at_ : List Rat) (isColumn : Bool := false) : List (List (Rat × Rat)) := at_.map (parts (if isColumn then turned (outline.flatten 0) else outline.flatten 0))

/-- spec 064 FR4: what lies on a line, by itself: the parts of a box at its lower side, in its middle, at its upper side and above it; of a triangle that leans; and of a box whose sides go around the same place twice. -/
def parts_of_a_line : Bool := decide <|
    partsAt [box 1 2 4 8] [0, 2, 5, 8, 9] = [[], [(1, 4)], [(1, 4)], [(1, 4)], []] ∧ partsAt [box 1 2 4 8] [0, 1, 3, 4, 5] true = [[], [(2, 8)], [(2, 8)], [(2, 8)], []] ∧
    partsAt [through [(0, 0), (6, 0), (9, 3)]] [0, 1, 3] = [[(0, 6)], [(3, 7)], [(9, 9)]] ∧ partsAt [box 0 0 9 9, box 2 2 5 5, box 4 4 7 7] [3, 9 / 2] = [[(0, 9)], [(0, 9)]] ∧
    partsAt [box 0 0 9 9, through [(2, 2), (2, 7), (5, 7), (5, 2)]] [1, 2, 3] = [[(0, 9)], [(0, 9)], [(0, 2), (5, 9)]]

#guard parts_of_a_line

/-- spec 064 FR4: corners on a line: on both sides of a rhombus, on one side of a box, and where an L is narrower above the line, with its lower part on the left and on the right. -/
def corners_on_a_line : Bool := decide <|
    partsAt [through [(0, 3), (3, 0), (6, 3), (3, 6)]] [0, 3, 6] = [[(3, 3)], [(0, 6)], [(3, 3)]] ∧ partsAt [through [(0, 0), (4, 0), (4, 4), (0, 4), (0, 2)]] [2] = [[(0, 4)]] ∧
    partsAt [through [(0, 0), (4, 0), (4, 4), (2, 4), (2, 2), (0, 2)]] [1, 2, 3] = [[(0, 4)], [(0, 4)], [(2, 4)]] ∧
    partsAt [through [(0, 0), (4, 0), (4, 2), (2, 2), (2, 4), (0, 4)]] [1, 2, 3] = [[(0, 4)], [(0, 4)], [(0, 2)]]

#guard corners_on_a_line

/-- spec 064 FR4: parts with a place in common are one, whatever their order, and the last one can end before one in front of it; and parts touch what they have one place in common with. -/
def parts_that_touch : Bool := decide <|
    joined [(5, 6), (1, 2), (2, 3), (0, 1 / 2), (1, 7)] = [(0, 1 / 2), (1, 7)] ∧ joined [(1, 7), (5, 6)] = [(1, 7)] ∧ joined [(5, 6), (1, 7)] = [(1, 7)] ∧ joined [(5, 6), (3, 4), (1, 2)] = [(1, 2), (3, 4), (5, 6)] ∧
    [(2, 3), (0, 1), (5 / 2, 3), (0, 1 / 2)].map (fun (a, b) => touches [(1, 2)] a b) = [true, true, false, false] ∧ touches [] 0 1 = false

#guard parts_that_touch

/-- spec 064 FR4: a number of `SCANTYPE` that is none of the four leaves rules 1 and 2 alone. -/
def rules_of_scan_types : Bool := decide <| [2, 3, 6, 7, 8].map dropout? = List.replicate 5 none ∧ [0, 1, 4, 5].map dropout? = [some ⟨false, true⟩, some ⟨false, false⟩, some ⟨true, true⟩, some ⟨true, false⟩]

#guard rules_of_scan_types

/-- spec 064 FR4: the word of `SCANCTRL`, bit by bit (`tt_instructions#scan-conversion-control`): with a threshold of 16 each of bits 8 to 10 turns dropouts on when its condition holds, and each of bits 11 to 13 turns them off
when its own does not. -/
def bits_of_dropout_control : Bool := decide <|
    let on (bits : Nat) (ppem : Rat) (isRotated isStretched : Bool) := isDropoutOn (bits * 0x100 + 0x10) ppem isRotated isStretched
    [16, 16 + 1 / 64].map (on 1 · false false) = [true, false] ∧ [true, false].map (on 2 99 · false) = [true, false] ∧ [true, false].map (on 4 99 false ·) = [true, false] ∧
    -- bits 9 and 11: a rotated glyph, if it is not larger; bits 8 and 12: a small one, if it is rotated; bits 8 and 13: if it is stretched
    [16, 17].map (on 10 · true false) = [true, false] ∧ [true, false].map (on 17 9 · false) = [true, false] ∧ [true, false].map (on 33 9 false ·) = [true, false] ∧ on 0 9 true true = false ∧
    isDropoutOn 0x100FF 99 false false = true ∧ isDropoutOn 0x10000 9 true true = false

#guard bits_of_dropout_control

end Fonts.TrueType.Scan.Test
