import Fonts.Interpreter.Test

/-!
# Tests of numbers, distances and points

What `Fonts.TrueType.Test` has one case of, at its edges: rounding with a device that makes distances longer and shorter, sizes that differ across and up, ClearType's finer grid, and points between others.
-/

namespace Fonts.TrueType.PointsTest

open Fonts.TrueType.Test

/-- What an action gives for a machine. -/
def given {α : Type} (x : Run α) (env : Env := at16) (m : Machine := ready) : Option α := match (x.run env).run m with | .ok a _ => some a | .error .. => none

/-- What a program leaves on the stack. -/
def stack (env : Env) (code : List UInt8) : Option (List Int) := (byPages env code).map (·.stack)

/-! ## Numbers -/

/-- spec 064 FR4: a vector of the length 1 has the nearest numbers that there are, 16384 for a whole one, whatever its length was: 3, 4 and 5 give 9830.4 and 13107.2; and one without a length is that of x. -/
def vectors : Bool := decide <|
    [(3, 4), (-3, 4), (300, -400), (0, 7), (0, -7), (5, 0), (1, 1), (0, 0), (1, 0)].map unit = [(9830, 13107), (-9830, 13107), (9830, -13107), (0, 16384), (0, -16384), (16384, 0), (11585, 11585), (16384, 0), (16384, 0)] ∧
    -- 16384 / √(1 + 200²) is 81.9, and 16384 · 200 / √(1 + 200²) is 16383.8
    unit (1, 200) = (82, 16384) ∧
    -- along a vector: 100 · 16384 / 16384, half of a unit away from 0 and a little less
    along (100, 7) (0x4000, 0) = 100 ∧ along (1, 0) (0x2000, 0) = 1 ∧ along (-1, 0) (0x2000, 0) = -1 ∧ along (1, 0) (0x1FFF, 0) = 0 ∧ along (20000, 30000) (9830, 13107) = 35999

#guard vectors

/-- spec 064 FR4: what is kept of a number on the stack are 32 bits with their sign (`tt_instructions#the-stack:1`). -/
def numbers_of_32_bits : Bool := decide <|
    given (do push 0x7FFFFFFF; push 1; Instruction.run .ADD 0; pop) = some (-0x80000000) ∧
    given (do push (-0x80000000); push 1; Instruction.run .SUB 0; pop) = some 0x7FFFFFFF ∧ given (do push 0x80000000; pop) = some (-0x80000000) ∧
    at16.bits = 32 ∧ ({ at16 with numbers := .freeType } : Env).bits = 64 ∧ ({ at16 with numbers := .skrifa } : Env).bits = 32

#guard numbers_of_32_bits

/-! ## Rounding -/

/-- spec 064 FR4: the states with a name (`tt_instructions#round-to-half-grid` and the pages behind it), each at both sides of where it goes on to the next value, and below 0, where a value is rounded like that above 0. -/
def states_of_rounding : Bool := decide <|
    let of (r : RoundState) (values : List Int) := values.map (r.apply 0 ·)
    of .toGrid [0, 31, 32, 95, 96, -31, -32] = [0, 0, 64, 64, 128, 0, -64] ∧ of .toHalfGrid [0, 63, 64, 127, 128, -1, -64] = [32, 32, 96, 96, 160, -32, -96] ∧
    of .toDoubleGrid [0, 15, 16, 47, 48, -15, -16] = [0, 0, 32, 32, 64, 0, -32] ∧ of .downToGrid [0, 63, 64, 127, -63, -64] = [0, 0, 64, 64, 0, -64] ∧ of .upToGrid [0, 1, 64, 65, -1, -65] = [0, 64, 64, 128, -64, -128]

#guard states_of_rounding

/-- spec 064 FR4: bytes of `SROUND` in which two parts are as large as they get (`tt_instructions#super-round`): 00:00:1111, 00:11:1111 and 01:11:1111, each as its period, phase and threshold. -/
def bytes_of_rounding : Bool := decide <|
    [0x0F, 0x3F, 0x7F].map (RoundState.ofByte? 64) = [some ⟨32, 0, 44⟩, some ⟨32, 48, 44⟩, some ⟨64, 48, 88⟩]

#guard bytes_of_rounding

/-- spec 064 FR4: the finer grid has so many lines in a pixel: every number of a state is as many times smaller. With the byte 0x58 and a fourth of a pixel, the values are 4, 20, 36 and so on. -/
def states_on_a_finer_grid : Bool := decide <|
    let r := (RoundState.ofByte? 64 0x58).get!
    (RoundState.toGrid.apply 0 · 16) <$> [0, 1, 2, 5, 6, 30, -2, -6] = [0, 0, 4, 4, 8, 32, -4, -8] ∧ (r.apply 0 · 4) <$> [0, 11, 12, 27, 28, -12] = [4, 4, 20, 20, 36, -20] ∧
    (RoundState.upToGrid.apply 0 · 2) <$> [0, 1, 32, 33] = [0, 32, 32, 64]

#guard states_on_a_finer_grid

/-- spec 064 FR4: a device that makes distances longer or shorter changes them before they are rounded: black ones are made shorter by it, white ones longer, and grey ones stay (`tt_instructing_glyphs#determining-distances`), on both sides of 0, and
none goes to the other side of it. The bits behind `ROUND` and `NROUND` say which. -/
def distances_of_devices : Bool := decide <|
    let device : Env := { at16 with compensation := 10 }
    let of (opcode : UInt8) (values : List Int) := values.map fun x => given (do push x; Instruction.run (if opcode < 0x6C then .ROUND else .NROUND) (opcode % 4).toNat; pop) device
    -- grey, black and white: 32 is rounded up, 22 is not any more, and 42 is; and the fourth type, which no font is to use, is grey
    of 0x68 [31, 32, -32] = [some 0, some 64, some (-64)] ∧ of 0x69 [41, 42, -41, -42] = [some 0, some 64, some 0, some (-64)] ∧ of 0x6A [21, 22, -21, -22] = [some 0, some 64, some 0, some (-64)] ∧ of 0x6B [31, 32] = [some 0, some 64] ∧
    of 0x6C [5, -5] = [some 5, some (-5)] ∧ of 0x6D [25, 5, 0, -5, -25] = [some 15, some 0, some 0, some 0, some (-15)] ∧ of 0x6E [25, 0, -25] = [some 35, some 10, some (-35)] ∧ of 0x6F [25] = [some 25] ∧
    -- with `ROFF` a distance is only changed by the device
    given (do Instruction.run .ROFF 0; push 25; Instruction.run .ROUND 1; pop) device = some 15 ∧ given (do Instruction.run .ROFF 0; push 25; Instruction.run .ROUND 0; pop) device = some 25

#guard distances_of_devices

/-! ## Sizes -/

/-- spec 064 FR4: pixels for an em along a vector: that across for one that is level, that up for one that is upright, and what is between them for others, as long as both parts together (`tt_instructions#measure-pixels-per-em`). -/
def pixels_along_vectors : Bool := decide <|
    let env : Env := { at16 with ppemX := 30, ppemY := 40 }
    let along (v : Vector) := given (ppemAlong v) env
    along (0x4000, 0) = some 30 ∧ along (0, 0x4000) = some 40 ∧ along (-0x4000, 0) = some 30 ∧
    -- three fifths and four fifths, which both numbers are a little below: √(18² + 32²) is 36.715, and √(24² + 24²) is 33.941, here in 1/16384 of 1/256
    (along (9830, 13107)).map (· * 4194304) = some 153991081 ∧ (along (13107, 9830)).map (· * 4194304) = some 142355416 ∧
    -- a root is cut: of 1.96 and 1.96 in units of its last place, 3.92 are less than the square of 2
    given (ppemAlong (1, 0x4000)) { env with ppemX := 7 / 1280, ppemY := 7 / 20971520 } = some (1 / 4194304) ∧
    -- straight up it is exactly the size, also where that has no end in 1/256
    given (ppemAlong (0, 0x4000)) { env with ppemY := 10 / 3 } = some (10 / 3) ∧ given (ppemAlong (0x4000, 0)) { env with ppemX := 10 / 3 } = some (10 / 3) ∧
    (along (9830, -13107)) = along (9830, 13107) ∧ given (ppemAlong (9830, 13107)) at16 = some 16 ∧
    -- MPPEM along both
    stack env [0x4B, 0x00, 0x4B] = some [40, 30]

#guard pixels_along_vectors

/-- spec 064 FR4: control values are kept for the larger size, and read and written for that of the direction: at 32 across and 16 up the one of 100 is 100 across and 50 up, and 30 that are written up are 60 across (`ttch01#the-control-value-program`).
`WCVTF` takes units of the font, of which an em has 512: 50 are 200 across and 100 up. -/
def control_values_in_both_directions : Bool := decide <|
    let env : Env := { at16 with ppemX := 32, ppemY := 16 }
    stack env [0xB0, 1, 0x45, 0x00, 0xB0, 1, 0x45] = some [50, 100] ∧ stack env [0x00, 0xB1, 1, 30, 0x44, 0xB0, 1, 0x45, 0x01, 0xB0, 1, 0x45] = some [60, 30] ∧
    stack env [0xB1, 1, 50, 0x70, 0xB0, 1, 0x45, 0x00, 0xB0, 1, 0x45] = some [100, 200] ∧ stack env [0x00, 0xB1, 1, 50, 0x70, 0xB0, 1, 0x45, 0x01, 0xB0, 1, 0x45] = some [200, 100] ∧
    -- without a size, as in the font program, a value is what it is
    stack { at16 with ppemX := 0, ppemY := 0 } [0xB0, 1, 0x45] = some [100] ∧ stack { at16 with ppemX := 0, ppemY := 0 } [0xB1, 1, 30, 0x44, 0xB0, 1, 0x45] = some [30] ∧
    -- there are four
    stack at16 [0xB0, 3, 0x45] = some [40] ∧ stack at16 [0xB0, 4, 0x45] = none ∧ stack at16 [0xB1, 3, 9, 0x44] = some [] ∧ stack at16 [0xB1, 4, 9, 0x44] = none ∧ stack at16 [0xB1, 4, 9, 0x70] = none

#guard control_values_in_both_directions

/-! ## ClearType -/

/-- A font that is fitted with ClearType, an old one unless its program says more. -/
def clear : Env := { at16 with rendering := { version := 40, isClearType := true } }

/-- spec 064 FR4: with ClearType there are 16 lines of the grid in a pixel across, and one in the other direction (`cleartype#cleartype-asymmetric-super-sampling`), or the other way round for stripes that lie. In the control value program of an old font there is
one (`cleartype#round-in-preprogram`), and in that of a font that knows ClearType 16. -/
def lines_of_the_grid : Bool := decide <|
    let round (env : Env) (before : List UInt8 := []) := stack env (before ++ [0xB0, 30, 0x68])
    let lying : Env := { clear with rendering := { clear.rendering with isVertical := true } }
    round at16 = some [0] ∧ round clear = some [32] ∧ round clear [0x00] = some [0] ∧ round lying = some [0] ∧ round lying [0x00] = some [32] ∧
    round { clear with program := .controlValue } = some [0] ∧ round { clear with program := .controlValue } [0xB1, 4, 3, 0x8E] = some [32] ∧ round { clear with program := .font } = some [32] ∧
    stack { clear with program := .controlValue } [0xB0, 40, 0x68] = some [64] ∧
    -- a vector that is not straight up has the finer grid, too, however little it leans
    round clear [0xB9, 0x00, 0x01, 0x40, 0x00, 0x0A] = some [32] ∧ round lying [0xB9, 0x40, 0x00, 0x00, 0x01, 0x0A] = some [32]

#guard lines_of_the_grid

/-- spec 064 FR4: across the finer grid the cut-in is a sixteenth of what it is otherwise and the smallest distance a half, each to the nearest 64th (`cleartype#cleartype-asymmetric-super-sampling`). -/
def cut_ins_and_smallest_distances : Bool := decide <|
    let of (x : Run Int) (env : Env) (g : Graphics) := given x env { ready with graphics := g }
    of controlValueCutIn clear {} = some 4 ∧ of controlValueCutIn at16 {} = some 68 ∧ of controlValueCutIn clear { controlValueCutIn := 7 } = some 0 ∧ of controlValueCutIn clear { controlValueCutIn := 8 } = some 1 ∧
    of controlValueCutIn clear { controlValueCutIn := 400 } = some 25 ∧ of controlValueCutIn clear { projection := (0, 0x4000) } = some 68 ∧
    of minimumDistance clear {} = some 32 ∧ of minimumDistance at16 {} = some 64 ∧ of minimumDistance clear { minimumDistance := 31 } = some 16 ∧ of minimumDistance clear { projection := (0, 0x4000) } = some 64

#guard cut_ins_and_smallest_distances

/-- spec 064 FR4: an old font with a vector of a line rounds down to whole pixels with `RDTG`, and to the finer grid with each of these things otherwise (`cleartype#rdtg`): with a vector of an axis, with another state, and when it knows ClearType. A vector from the
stack, or of an axis, is none of a line any more. -/
def down_to_the_grid_for_lines : Bool := decide <|
    -- SPVTL[0] from point 0 to point 1, which is level, as is SVTCA[x]
    let line : List UInt8 := [0xB1, 1, 0, 0x06]
    let round (code : List UInt8) := stack clear (code ++ [0xB0, 63, 0x68])
    round (line ++ [0x7D]) = some [0] ∧ round [0x7D] = some [60] ∧ round (line ++ [0x18]) = some [64] ∧ round ([0xB1, 4, 3, 0x8E] ++ line ++ [0x7D]) = some [60] ∧ round (line ++ [0x01, 0x7D]) = some [60] ∧
    stack clear (line ++ [0x7D, 0xB0, 127, 0x68]) = some [64] ∧
    round (line ++ [0xB9, 0x40, 0x00, 0x00, 0x00, 0x0A, 0x7D]) = some [60] ∧ round (line ++ [0x05, 0x7D]) = some [0] ∧
    -- SFVTL is about the other vector
    round ([0xB1, 1, 0, 0x08, 0x7D]) = some [60]

#guard down_to_the_grid_for_lines

/-! ## Points -/

/-- spec 064 FR4: a point moves along the freedom vector until it is as far as is wanted on the projection vector (`tt_instructing_glyphs#determining-distances`): at 45° to it √2 times as far, and with both at a right angle by the distance itself. -/
def moves_between_vectors : Bool := decide <|
    let moved (projection freedom : Vector) (distance : Int) := given (movedBy (5, 7) distance) at16 { ready with graphics := { projection, freedom } }
    moved (0x4000, 0) (0x4000, 0) 100 = some (105, 7) ∧ moved (0, 0x4000) (0, 0x4000) 100 = some (5, 107) ∧ moved (0x4000, 0) slanted 100 = some (105, 107) ∧ moved slanted (0x4000, 0) 100 = some (146, 7) ∧ moved slanted slanted 100 = some (76, 78) ∧
    moved (0x4000, 0) (-0x4000, 0) 100 = some (105, 7) ∧ moved (0x4000, 0) (0, 0x4000) 100 = some (5, 107) ∧ moved (0x4000, 0) (0, 0x4000) (-100) = some (5, -93) ∧
    -- with three and four fifths: 100 · 5 / 3 along (3, 4)/5 are 100 and 133 1/3
    moved (0x4000, 0) (9830, 13107) 100 = some (105, 140) ∧ moved (0, 0x4000) (9830, 13107) 100 = some (80, 107)

#guard moves_between_vectors

/-- spec 064 FR4: what a move takes of the work that there is: 1, and a loop 1 more for each point (Annex G). -/
def work_of_moves : Bool := decide <|
    let left (x : Run Unit) := given (do x; return (← get).work) at16 { ready with work := 100, stack := [1, 2, 3, 4], height := 4 }
    left (move 1 1 5) = some 99 ∧ left (forLoop fun _ => pure ()) = some 99 ∧ left (do setGraphics ({ · with loop := 3 }); forLoop fun p => move 1 p 1) = some 94 ∧ left (do setGraphics ({ · with loop := 0 }); forLoop fun p => move 1 p 1) = some 100 ∧
    left (pay 100) = some 0 ∧ left (pay 101) = none

#guard work_of_moves

/-- spec 064 FR4: a move that a large number would make more than 32 bits can hold is not made wrong by what comes between: 2^30 along a vector at 45° and back. -/
def far_moves : Bool := decide <|
    (given (movedBy (0, 0) (2 ^ 30)) at16 { ready with graphics := { projection := (0x4000, 0), freedom := (11585, 11585) } }) = some (2 ^ 30, 2 ^ 30) ∧
    (given (movedBy (0, 0) 1000000) at16 { ready with graphics := { projection := (0x4000, 0), freedom := (0, 0x4000) } }) = some (0, 1000000)

#guard far_moves

/-- spec 064 FR4: a point that no program has touched goes with the nearer one of two that were touched if it was beside both, and in proportion between them if it was between (`tt_instructions#interpolate-untouched-points-through-the-outline`). Which of both comes first does
not matter, and one at the place of a touched one goes with that. -/
def places_between_points : Bool := decide <|
    let of (xs : List Int) := (xs.map (between (10, 20) (30, 100) ·), xs.map (between (30, 100) (10, 20) ·))
    of [0, 10, 11, 15, 29, 30, 40] = ([10, 20, 24, 40, 96, 100, 110], [10, 20, 24, 40, 96, 100, 110]) ∧
    -- two that change their order, by whichever of both comes first
    between (10, 20) (30, 5) 15 = 16 ∧ between (30, 5) (10, 20) 15 = 16 ∧ between (10, 20) (30, 5) 40 = 15 ∧
    -- two at one place that went to different ones: nothing is between them
    between (10, 20) (10, 50) 10 = 20 ∧ between (10, 20) (10, 50) 11 = 51 ∧ between (10, 20) (10, 50) 9 = 19 ∧ between (-10, -20) (-30, -100) (-15) = -40

#guard places_between_points

/-- spec 064 FR4: contours are closed, and each is by itself: behind the last touched point of one comes its first one, a contour without one stays, and one with a single one goes along with it. -/
def contours_between_points : Bool := decide <|
    let pairs (touched : List Nat) := interpolate #[2, 5, 6, 9] (Array.range 10 |>.map Int.ofNat) (Array.range 10 |>.map touched.contains) fun one other p => ((100 * one + 10 * other + p : Nat) : Int)
    pairs [] = #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ∧ pairs [1] = #[110, 1, 112, 3, 4, 5, 6, 7, 8, 9] ∧ pairs [3, 5] = #[0, 1, 2, 3, 354, 5, 6, 7, 8, 9] ∧ pairs [4] = #[0, 1, 2, 443, 4, 445, 6, 7, 8, 9] ∧
    pairs [7, 8] = #[0, 1, 2, 3, 4, 5, 6, 7, 8, 879] ∧ pairs [6, 9] = #[0, 1, 2, 3, 4, 5, 6, 997, 998, 9] ∧ pairs [0, 1, 2] = #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ∧
    -- before the first touched point stands the last one of the contour
    pairs [1, 2] = #[210, 1, 2, 3, 4, 5, 6, 7, 8, 9] ∧
    interpolate #[6] (Array.range 7 |>.map Int.ofNat) #[false, true, false, true, false, true, false] (fun one other p => ((100 * one + 10 * other + p : Nat) : Int)) = #[510, 1, 132, 3, 354, 5, 516]

#guard contours_between_points

/-- spec 064 FR4: zones and points that are not there stop a program, and in text that stands between pixels nothing moves the point of the advance, the third from the end, while the ones beside it move (`tt_instructions#get-information`). -/
def points_that_are_there : Bool := decide <|
    let between : Env := { at16 with rendering := { version := 40, isClearType := true, isSubpixelPositioned := true } }
    let put (env : Env) (k p : Nat) := given (do TrueType.put k p (3, 4); current k p) env
    put at16 1 9 = some (3, 4) ∧ put at16 1 10 = none ∧ put at16 0 3 = some (3, 4) ∧ put at16 0 4 = none ∧ put at16 2 0 = none ∧ [6, 7, 8, 9].map (put between 1 ·) = [some (3, 4), some (128, 0), some (3, 4), some (3, 4)] ∧
    -- also when nobody asks for the point behind that
    given (TrueType.put 1 9 (3, 4)) = some () ∧ given (TrueType.put 1 10 (3, 4)) = none ∧
    -- zone 0 has four points, and the second one is none of an advance
    put between 0 1 = some (3, 4) ∧ given (original 1 9) = some (0, -20) ∧ given (original 1 10) = none ∧ given (zone 2) = none ∧
    (given (do TrueType.put 1 1 (2 ^ 31, -2 ^ 31 - 1); current 1 1)) = some (-2 ^ 31, 2 ^ 31 - 1)

#guard points_that_are_there

end Fonts.TrueType.PointsTest
