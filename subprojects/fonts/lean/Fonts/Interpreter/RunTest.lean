import Fonts.Interpreter.PointsTest

/-!
# Tests of the instructions at their edges

`Fonts.TrueType.Test` has a case for each instruction. Here are the others that a page asks for: both sides of a comparison, numbers that are too large, parts of a program that are passed over, and what an old font gets with ClearType.
-/

namespace Fonts.TrueType.RunTest

open Fonts.TrueType.Test Fonts.TrueType.PointsTest

/-- The points that a program moves, as in `Behind`, or nothing for one that stops. -/
def moved (env : Env) (code : List UInt8) : Option (List (Nat × Int × Int × Nat)) := (byPages env code).map (·.moved)

/-! ## The stream and the order -/

/-- spec 064 FR4: a part that is passed over is so with its numbers, which can have the codes of `ELSE` and `EIF` (`tt_instructions#if-test`): behind PUSHB, NPUSHB, PUSHW and NPUSHW of one number and of two. -/
def numbers_that_are_passed_over : Bool :=
    let over (code : List UInt8) := stack at16 ([0xB0, 0, 0x58] ++ code ++ [0xB0, 5, 0x1B, 0xB0, 6, 0x59, 0xB0, 9])
    [[0xB0, 0x1B], [0xB1, 0x1B, 0x59], [0x40, 1, 0x1B], [0x40, 2, 0x59, 0x1B], [0x40, 0], [0xB8, 0x1B, 0x59], [0xB9, 0x1B, 0x59, 0x59, 0x1B], [0x41, 1, 0x1B, 0x59], [0x41, 2, 0x1B, 0x1B, 0x59, 0x59], [0x41, 0], []].map over == List.replicate 11 (some [9, 6]) &&
    -- where a number ends before the codes, they count
    over [0xB0, 7, 0x59, 0xB0, 8, 0xB0, 0, 0x58] == some [9, 6, 8]

#guard numbers_that_are_passed_over

/-- spec 064 FR4: tests inside of tests: each `ELSE` and each `EIF` belongs to the last `IF` that is open (`tt_instructions#if-test`, `tt_instructions#else`). -/
def tests_inside_of_tests : Bool :=
    -- IF { IF 1 ELSE 2 EIF } ELSE { IF 3 ELSE 4 EIF } EIF
    let inner (yes no : UInt8) : List UInt8 := [0x58, 0xB0, yes, 0x1B, 0xB0, no, 0x59]
    let both (outer one other : UInt8) := stack at16 ([0xB2, one, other, outer, 0x58, 0x23, 0x21] ++ inner 1 2 ++ [0x1B, 0x21] ++ inner 3 4 ++ [0x59, 0xB0, 9])
    both 1 0 1 == some [9, 1] && both 1 0 0 == some [9, 2] && both 0 1 0 == some [9, 3] && both 0 0 0 == some [9, 4] &&
    -- three that are open at once, all passed over, without `ELSE`
    stack at16 [0xB0, 0, 0x58, 0x58, 0x58, 0x59, 0xB0, 1, 0x59, 0xB0, 2, 0x59, 0xB0, 3] == some [3] &&
    -- any number that is not 0 is true, also one below
    [[0xB0, 2], [0xB8, 0xFF, 0xFF], [0xB0, 0]].map (fun n => stack at16 (n ++ inner 1 2)) == [some [1], some [1], some [2]] &&
    -- a second `ELSE` is passed over, too, and a part that is not done ends at the first one
    stack at16 [0xB0, 1, 0x58, 0xB0, 5, 0x1B, 0xB0, 6, 0x1B, 0xB0, 7, 0x59, 0xB0, 9] == some [9, 5] && stack at16 [0xB0, 0, 0x58, 0xB0, 5, 0x1B, 0xB0, 6, 0x1B, 0xB0, 7, 0x59, 0xB0, 9] == some [9, 6] &&
    -- a test that has no end
    stack at16 [0xB0, 0, 0x58, 0xB0, 1] == none && stack at16 [0xB0, 1, 0x58, 0xB0, 1, 0x1B] == none && stack at16 [0xB0, 1, 0x58, 0xB0, 1] == some [1]

#guard tests_inside_of_tests

/-- spec 064 FR4: jumps count from the instruction itself, to both sides, and none goes in front of the program (`tt_instructions#jump-relative-on-true`, `#jump`, `#jump-relative-on-false`); a program that jumps behind itself is at its end. -/
def jumps : Bool :=
    let on (e : UInt8) (code : UInt8) := stack at16 [0xB1, 3, e, code, 0xB0, 5, 0xB0, 9]
    on 1 0x78 == some [9] && on 0 0x78 == some [9, 5] && on 1 0x79 == some [9, 5] && on 0 0x79 == some [9] && on 2 0x78 == some [9] &&
    -- back to the start of the program, whose loop ends when the number there is 0: PUSHB is jumped over the second time
    stack at16 [0xB0, 2, 0xB0, 1, 0x61, 0x20, 0xB8, 0xFF, 0xF8, 0x23, 0x78] == some [0] &&
    -- to the first byte as long as nothing is on the stack, and one in front of it
    stack at16 [0x24, 0x20, 0xB8, 0xFF, 0xFA, 0x23, 0x79] == some [1, 0] && stack at16 [0x24, 0x20, 0xB8, 0xFF, 0xF9, 0x23, 0x79] == none && stack at16 [0xB0, 50, 0x1C] == some [] && stack at16 [0xB0, 1, 0x1C, 0xB0, 8] == some [8]

#guard jumps

/-- spec 064 FR4: functions: the last definition of a number counts, one is called inside of another and goes on behind it, and one that is called no time or fewer is not (`tt_instructions#loop-and-call-function`, `#function-definition`). Their number is one of those that `maxp` has. -/
def functions : Bool :=
    let define (f : UInt8) (code : List UInt8) : List UInt8 := [0xB0, f, 0x2C] ++ code ++ [0x2D]
    stack before (define 1 [0xB0, 5] ++ define 1 [0xB0, 6] ++ define 2 [0xB0, 7] ++ [0xB0, 1, 0x2B, 0xB0, 2, 0x2B]) == some [7, 6] &&
    stack before (define 1 [0xB0, 5] ++ define 2 [0xB0, 1, 0x2B, 0xB0, 6] ++ [0xB0, 2, 0x2B, 0xB0, 7]) == some [7, 6, 5] &&
    [[0xB0, 2], [0xB0, 1], [0xB0, 0], [0xB8, 0xFF, 0xFF]].map (fun count => stack before (define 1 [0xB0, 5] ++ count ++ [0xB0, 1, 0x2A])) == [some [5, 5], some [5], some [], some []] &&
    stack before (define 3 []) == some [] && stack before (define 4 []) == none && stack at16 (define 1 []) == none && stack before [0xB0, 1, 0x2B] == none && stack before [0x2D] == none && stack before [0xB0, 1, 0x2C, 0xB0] == none &&
    -- a function can have an instruction that the font defines behind it
    stack before (define 1 [0xA0, 0xB0, 5] ++ [0xB0, 0xA0, 0x89, 0xB0, 7, 0x2D] ++ [0xB0, 1, 0x2B]) == some [5, 7] &&
    -- what `ENDF` looks like in the numbers of a definition is none
    stack before (define 1 [0xB8, 0x2D, 0x2D] ++ [0xB0, 1, 0x2B]) == some [0x2D2D] && stack before (define 1 [0x41, 1, 0x2D, 0x2D] ++ [0xB0, 1, 0x2B]) == some [0x2D2D]

#guard functions

/-- spec 064 FR4, FR10: where a definition ends, which is its `ENDF`, and how many functions can be inside of each other: 100 (Annex G). -/
def definitions : Bool :=
    let deep (n : UInt8) := stack before [0xB0, 1, 0x2C, 0xB0, 1, 0x61, 0x20, 0x58, 0xB0, 1, 0x2B, 0x59, 0x2D, 0xB1, n, 1, 0x2B]
    (after [0xB0, 1, 0x2C, 0xB0, 5, 0x2D] before).map (fun m => m.functions.map fun (f, d) => (f, d.body.offset, d.last)) == some [(1, 3, 5)] &&
    -- a function that calls itself as often as the number on the stack says
    deep 100 == some [0] && deep 101 == none

#guard definitions

/-- spec 064 FR4: a font gives an instruction to a code that has none, the low byte of a number alone, the last definition counts, and a code that an instruction has keeps it, but for `GETVARIATION` (`tt_instructions#instruction-definition`, `#get-variation:3,4`). -/
def instructions_of_a_font : Bool :=
    let define (code : List UInt8) (own : List UInt8) : List UInt8 := code ++ [0x89] ++ own ++ [0x2D]
    let own := define [0xB0, 0x91] [0xB0, 5] ++ [0x91]
    let version (n : Nat) : Env := { before with axes := #[1], rendering := { version := n } }
    stack before (define [0xB0, 0xA0] [0xB0, 5] ++ define [0xB0, 0xA0] [0xB0, 6] ++ define [0xB0, 0xA1] [0xB0, 7] ++ [0xA0, 0xA1]) == some [7, 6] &&
    stack before (define [0xB8, 0x01, 0xA0] [0xB0, 5] ++ [0xA0]) == some [5] && stack before (define [0xB0, 0x20] [0xB0, 5] ++ [0xB0, 8, 0x20]) == some [8, 8] && stack before [0xA0] == none && stack at16 (define [0xB0, 0xA0] []) == none &&
    -- without axes, or for a scaler before 42, the definition counts
    stack { before with rendering := {} } own == some [5] && stack (version 42) own == some [1] && stack (version 41) own == some [5] && stack (version 43) own == some [1] && stack before (define [0xB0, 0x90] [0xB0, 5] ++ define [0xB0, 0x92] [0xB0, 6] ++ [0x90, 0x92]) == some [6, 5]

#guard instructions_of_a_font

/-- spec 064 FR10: what each part of a program takes of the work: 1 for an instruction, 1 more for each number that it pushes, takes up or passes over, and for each point of an interpolation (Annex G). -/
def work_of_programs : Bool :=
    let left (code : List UInt8) (env : Env := before) := match ((runProgram (.ofFile ⟨code.toArray⟩)).run env).run { ready with work := 1000 } with | .ok _ m => some (1000 - m.work) | .error .. => none
    left [] == some 0 && left [0xB2, 1, 2, 3] == some 4 && left [0x40, 3, 1, 2, 3] == some 4 && left [0xB2, 1, 2, 2, 0x25] == some 7 && left [0x31] == some 11 &&
    -- passed over: `POP` and `EIF`; and a definition: `POP`, `POP` and `ENDF`
    left [0xB0, 0, 0x58, 0x21, 0x59] == some 5 && left [0xB0, 1, 0x2C, 0x21, 0x21, 0x2D] == some 6 &&
    -- FLIPRGOFF of three points, FLIPPT of one, DELTAP1 of two for another size, and SHC of three
    left [0xB1, 1, 3, 0x82] == some 7 && left [0xB0, 1, 0x80] == some 4 && left [0x40, 5, 0, 1, 0, 1, 2, 0x5D] == some 9 && left [0xB0, 1, 0x35] == some 6 &&
    (match ((runProgram (.ofFile ⟨#[0xB0, 1, 0x21]⟩)).run before).run { ready with work := 2 } with | .ok .. => false | .error .. => true) == true

#guard work_of_programs

/-! ## The graphics state -/

/-- spec 064 FR4: vectors: one of a line goes from the second point to the first, and a right angle from it against the clock (`tt_instructions#set-projection_vector-to-line`); two points at one place give the direction of x whatever the flag says. A vector from the
stack has 16 bits for each of its numbers, with their signs. -/
def vectors_of_instructions : Bool :=
    let projection (code : List UInt8) := stack at16 (code ++ [0x0C])
    -- from point 3 at (10, 90) to point 4 at (50, 70): 40 and -20, and at a right angle 20 and 40
    projection [0xB1, 4, 3, 0x06] == some [-7327, 14654] && projection [0xB1, 4, 3, 0x07] == some [14654, 7327] && projection [0xB1, 3, 4, 0x06] == some [7327, -14654] &&
    projection [0xB1, 0, 6, 0x06] == some [0, 16384] && projection [0xB1, 0, 6, 0x07] == some [0, 16384] &&
    projection [0xB9, 0x80, 0x00, 0x00, 0x00, 0x0A] == some [0, -16384] && projection [0xB9, 0x00, 0x00, 0xC0, 0x00, 0x0A] == some [-16384, 0] &&
    -- numbers beyond 16 bits, of which only the low half counts, with its sign
    [(0x14000, 0x10000), (0x10000, -0x24000), (0x8000, 0), (0x17FFF, 0), (-0x8001, 0)].map (fun (x, y) => given (do push x; push y; Instruction.run .SPVFS 0; return (← get).graphics.projection)) ==
      [(16384, 0), (0, -16384), (-16384, 0), (16384, 0), (16384, 0)].map some

#guard vectors_of_instructions

/-- spec 064 FR4: a new projection vector takes away that of a line of the original outline, and a new freedom vector does not (`tt_instructions#set-dual-projection_vector-to-line`). Point 2 was moved, so both outlines have another line. A vector with a second
one is none of those that `RDTG` rounds to whole pixels for (`cleartype#rdtg`). -/
def vector_of_the_original_outline : Bool :=
    let line : List UInt8 := [0xB1, 2, 64, 0x38, 0xB1, 1, 2, 0x86]
    (after (line ++ [0x05]) at16 ready).map (·.graphics.dual?) == some (some (0, -16384)) && (after (line ++ [0x03]) at16 ready).map (·.graphics.dual?) == some none && (after line at16 ready).map (·.isLineProjection) == some false &&
    (after (line ++ [0x0E]) at16 ready).map (·.graphics.dual?) == some (some (0, -16384))

#guard vector_of_the_original_outline

/-- spec 064 FR4: numbers of which only a part counts: the low byte for `SROUND`, the low 16 bits for the words of the scan converter, and zones that are 0 or 1 (`tt_instructions#super-round`, `#scan-conversion-control`, `#scantype`, `#set-zone-pointer-0`). -/
def parts_of_numbers : Bool :=
    stack at16 [0xB8, 0x01, 0x58, 0x76, 0xB0, 48, 0x68] == some [80] && stack at16 [0xB8, 0xFF, 0x58, 0x76, 0xB0, 48, 0x68] == some [80] && stack at16 [0xB0, 0xC0, 0x76] == none &&
    -- -1 and 0x10001
    statesOf [0xB8, 0xFF, 0xFF, 0x85] == some (0xFFFF, 0, false, false, false) && statesOf [0xB8, 0xFF, 0xFF, 0x8D] == some (0, 0xFFFF, false, false, false) &&
    (given (do push 0x10001; Instruction.run .SCANCTRL 0; push 0x20005; Instruction.run .SCANTYPE 0; return ((← get).graphics.scanControl, (← get).graphics.scanType))) == some (1, 5) &&
    [0, 1, 2].map (fun (n : UInt8) => (after [0xB0, n, 0x16] at16 ready).map fun m => (m.graphics.zp0, m.graphics.zp1, m.graphics.zp2)) == [some (0, 0, 0), some (1, 1, 1), none] &&
    -- the grid at 45° has periods of 45 64ths and a fourth of one: 11.3 for the phase
    (given (do push 0x58; Instruction.run .S45ROUND 0; return (← get).graphics.rounding?.map fun r => ((r.period * 0x10000).floor, r.phase == r.period / 4, r.threshold == r.period / 2))) == some (some (2965821, true, true))

#guard parts_of_numbers

/-- spec 064 FR4: `INSTCTRL` takes each selector with its own two values, in the programs that may use it, and another pair does nothing (`tt_instructions#instruction-execution-control:1,2`). -/
def selectors_of_control : Bool :=
    let of (env : Env) (all : List (UInt8 × UInt8)) := (statesOf (all.flatMap fun (value, selector) => [0xB1, value, selector, 0x8E]) env).map fun (_, _, a, b, c) => (a, b, c)
    let font : Env := { before with program := .font }
    of before [(1, 1)] == some (true, false, false) && of before [(1, 1), (0, 1)] == some (false, false, false) && of before [(1, 1), (2, 1), (4, 1)] == some (true, false, false) &&
    of before [(2, 2)] == some (false, true, false) && of before [(2, 2), (0, 2)] == some (false, false, false) && of before [(2, 2), (1, 2), (4, 2)] == some (false, true, false) &&
    of before [(4, 3)] == some (false, false, true) && of before [(4, 3), (0, 3)] == some (false, false, false) && of before [(4, 3), (1, 3), (2, 3)] == some (false, false, true) &&
    of before [(0, 4), (4, 4), (1, 0), (2, 0), (4, 0)] == some (false, false, false) && of before [(1, 1), (2, 2), (4, 3), (0, 0), (0, 4)] == some (true, true, true) &&
    [of at16, of font].map (fun of => [[(1, 1)], [(2, 2)], [(4, 3)]].map of) ==
      [[some (false, false, false), some (false, false, false), some (false, false, true)], [some (false, false, false), some (false, false, false), some (false, false, false)]]

#guard selectors_of_control

/-- spec 064 FR4: what every glyph begins with: the vectors, zones, reference points and the loop are those of the table of defaults, and all else is what the control value program has left, or that of the table, too, if it says so (`ttch01#the-graphics-state`). -/
def states_of_glyphs : Bool :=
    let other : Graphics := {
      autoFlip := false, controlValueCutIn := 1, deltaBase := 2, deltaShift := 4, dual? := some (1, 2), freedom := (3, 4), projection := (5, 6), zp0 := 0, zp1 := 0, zp2 := 0, inhibitsGlyphs := true, isNativeClearType := true, loop := 7
      minimumDistance := 8, rounding? := none, rp0 := 9, rp1 := 10, rp2 := 11, scanControl := 12, scanType := 13, singleWidthCutIn := 14, singleWidthValue := 15 }
    other.forGlyph == { other with dual? := none, freedom := (16384, 0), projection := (16384, 0), zp0 := 1, zp1 := 1, zp2 := 1, loop := 1, rp0 := 0, rp1 := 0, rp2 := 0 } &&
    { other with ignoresControlValueProgram := true }.forGlyph == { inhibitsGlyphs := true, ignoresControlValueProgram := true } &&
    -- the table: 17/16 of a pixel, a base of 9 and a shift of 3, a pixel for the smallest distance, no width of its own, and everything at the grid
    ({} : Graphics) == {
      autoFlip := true, controlValueCutIn := 68, deltaBase := 9, deltaShift := 3, dual? := none, freedom := (16384, 0), projection := (16384, 0), zp0 := 1, zp1 := 1, zp2 := 1, inhibitsGlyphs := false, ignoresControlValueProgram := false
      isNativeClearType := false, loop := 1, minimumDistance := 64, rounding? := some ⟨64, 0, 32⟩, rp0 := 0, rp1 := 0, rp2 := 0, scanControl := 0, scanType := 0, singleWidthCutIn := 0, singleWidthValue := 0 }

#guard states_of_glyphs

/-! ## Numbers -/

/-- spec 064 FR4: comparing and logic at both sides of their edges (`tt_instructions#logical-functions`): for the pairs (3, 5), (5, 5) and (5, 3), and of truth for 0 and others. -/
def comparing : Bool :=
    let of (code : UInt8) := [(3, 5), (5, 5), (5, 3)].map fun (a, b) => stack at16 [0xB1, a, b, code]
    let truth (code : UInt8) := [(0, 0), (0, 2), (3, 0), (3, 2)].map fun (a, b) => stack at16 [0xB1, a, b, code]
    of 0x50 == [some [1], some [0], some [0]] && of 0x51 == [some [1], some [1], some [0]] && of 0x52 == [some [0], some [0], some [1]] && of 0x53 == [some [0], some [1], some [1]] && of 0x54 == [some [0], some [1], some [0]] && of 0x55 == [some [1], some [0], some [1]] &&
    truth 0x5A == [some [0], some [0], some [0], some [1]] && truth 0x5B == [some [0], some [1], some [1], some [1]] && [0, 1, 2].map (fun (e : UInt8) => stack at16 [0xB0, e, 0x5C]) == [some [1], some [0], some [0]]

#guard comparing

/-- spec 064 FR4: whether a number is odd or even once it is rounded, by the state (`tt_instructions#odd`, `#even`): 1.5 pixels are 2, 2.5 are 3, 3 and 4 are themselves, and -1 is odd. -/
def odd_and_even : Bool :=
    let of (code : UInt8) (before : List UInt8 := []) := [[0xB0, 0], [0xB0, 31], [0xB0, 64], [0xB0, 96], [0xB0, 128], [0xB0, 160], [0xB0, 192], [0xB8, 1, 0], [0xB8, 0xFF, 0xC0], [0xB8, 0xFF, 0x80]].map fun n => stack at16 (before ++ n ++ [code])
    of 0x56 == [some [0], some [0], some [1], some [0], some [0], some [1], some [1], some [0], some [1], some [0]] && of 0x57 == [some [1], some [1], some [0], some [1], some [1], some [0], some [0], some [1], some [0], some [1]] &&
    -- with RDTG 96 are one pixel, and 160 are two
    (of 0x56 [0x7D])[3]! == some [1] && (of 0x56 [0x7D])[5]! == some [0] && (of 0x57 [0x7D])[3]! == some [0]

#guard odd_and_even

/-- spec 064 FR4: 26.6 numbers: a product is the nearest 64th, a quotient is cut toward 0, and whole pixels below and above are below and above for negative numbers, too (`tt_instructions#arithmetic-and-math-instructions`). -/
def arithmetic : Bool :=
    let of (code : UInt8) (a b : Int) := given (do push a; push b; Instruction.run ((Instruction.of? code.toNat).get!.1) 0; pop)
    let one (code : UInt8) (a : Int) := given (do push a; Instruction.run ((Instruction.of? code.toNat).get!.1) 0; pop)
    of 0x63 3 32 == some 2 && of 0x63 3 31 == some 1 && of 0x63 (-3) 32 == some (-2) && of 0x63 (-3) 31 == some (-1) && of 0x62 200 3 == some 4266 && of 0x62 (-200) 3 == some (-4266) && of 0x62 200 (-3) == some (-4266) && of 0x62 1 64 == some 1 && of 0x62 1 65 == some 0 &&
    [0, 63, 64, 127, -1, -64, -65].map (one 0x66 ·) == [some 0, some 0, some 64, some 64, some (-64), some (-64), some (-128)] && [0, 1, 64, 65, -1, -63, -64, -65].map (one 0x67 ·) == [some 0, some 64, some 64, some 128, some 0, some 0, some (-64), some (-64)] &&
    one 0x64 (-7) == some 7 && one 0x64 7 == some 7 && one 0x65 7 == some (-7) && of 0x8B (-7) 3 == some 3 && of 0x8B 3 (-7) == some 3 && of 0x8C (-7) 3 == some (-7) && of 0x8C 3 (-7) == some (-7)

#guard arithmetic

/-- spec 064 FR4: elements of the stack by their places: the top is the first, and how many there are goes with each instruction (`tt_instructions#managing-the-stack`). -/
def places_on_the_stack : Bool :=
    let five : List UInt8 := [0xB4, 5, 4, 3, 2, 1]
    let of (code : List UInt8) := stack at16 (five ++ code)
    [1, 2, 5, 6, 0].map (fun (k : UInt8) => of [0xB0, k, 0x25]) == [some [1, 1, 2, 3, 4, 5], some [2, 1, 2, 3, 4, 5], some [5, 1, 2, 3, 4, 5], none, none] &&
    [1, 2, 5, 6, 0].map (fun (k : UInt8) => of [0xB0, k, 0x26]) == [some [1, 2, 3, 4, 5], some [2, 1, 3, 4, 5], some [5, 1, 2, 3, 4], none, none] &&
    [[0x24], [0xB0, 2, 0x26, 0x24], [0xB0, 2, 0x25, 0x24], [0x22, 0x24], [0x21, 0x21, 0x24], [0x8A, 0x24], [0x20, 0x24]].map (fun code => (of code).bind (·.head?)) == [some 5, some 5, some 6, some 0, some 3, some 5, some 6] &&
    of [0x8A] == some [3, 1, 2, 4, 5] && stack at16 [0x21] == none && stack at16 [0xB1, 1, 2, 0x8A] == none

#guard places_on_the_stack

/-! ## What the font is told -/

/-- spec 064 FR4: the answers of `GETINFO`, each bit alone and all at once, by the table of `tt_instructions#get-information`: which versions of a scaler know a question, from the first to the last one that the table has. -/
def information_of_scalers : Bool :=
    let all (version : Nat) : Env := { at16 with isRotated := true, ppemY := 17, rendering := {
      version, isGrayscale := true, isClearType := true, hasCompatibleWidths := true, isSymmetricallySmoothed := true, isBgr := true, isSubpixelPositioned := true, isSymmetric := true, isGrayClearType := true } }
    let asked (env : Env) (selector : Nat) := given (information selector) env
    -- bit by bit: the version, and then a bit that is 7 places above the one that asks
    (List.range 13).map (fun k => asked (all 42) (2 ^ k)) == some 42 :: (List.range' 8 12).map (fun k => some (2 ^ k)) && asked (all 42) 0x1FFF == some (0xFFF00 + 42) && asked (all 42) 0 == some 0 && asked (all 42) (2 ^ 13 + 2 ^ 14) == some 0 &&
    -- which bits each version has an answer for
    [4, 5, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 64, 65].map (fun version => (asked (all version) 0x1FFE).map (· / 0x200)) ==
      [1, 7, 7, 1, 9, 9, 25, 249, 249, 505, 2041, 2047, 2047, 1].map some &&
    -- a scaler that does none of it, for a glyph as it is
    asked { at16 with rendering := {} } 0x1FFF == some (0xC00 + 42) && asked at16 0x1FFF == some 40

#guard information_of_scalers

/-- spec 064 FR4: `GETINFO` takes a number of 32 bits, which one below 0 is, too: -1 asks for all, and 2^31 + 1 for the version and something that no bit is for. -/
def selectors_below_zero : Bool :=
    stack { at16 with rendering := {} } [0xB8, 0xFF, 0xFF, 0x88] == some [0xC00 + 42] && given (do push (-0x7FFFFFFF); Instruction.run .GETINFO 0; pop) == some 40 && given (do push (-0x80000000); Instruction.run .GETINFO 0; pop) == some 0

#guard selectors_below_zero

/-! ## Moves -/

/-- spec 064 FR4: a distance that is near to the value for one width gets that: nearer than the cut-in, and not as near (`tt_instructing_glyphs#the-single_width_cut_in`), so that none on the other side of 0 is near to it. The value is 50 units, which are 100 here. -/
def one_width : Bool :=
    let of (distance : Int) := given (singleWidth? distance) at16 { ready with graphics := { singleWidthCutIn := 10, singleWidthValue := 50 } }
    [90, 91, 100, 109, 110, -91, -90, 0].map of == [some none, some (some 100), some (some 100), some (some 100), some none, some none, some none, some none] &&
    given (singleWidth? 0) at16 { ready with graphics := { singleWidthCutIn := 10, singleWidthValue := 0 } } == some (some 0) && given (singleWidth? 0) == some none &&
    -- a large cut-in reaches over 0
    given (singleWidth? 0) at16 { ready with graphics := { singleWidthCutIn := 101, singleWidthValue := 50 } } == some (some 100) &&
    given (singleWidth? 95) at16 { ready with graphics := { singleWidthCutIn := 10, singleWidthValue := -50 } } == some none &&
    given (singleWidth? (-95)) at16 { ready with graphics := { singleWidthCutIn := 10, singleWidthValue := -50 } } == some (some (-100))

#guard one_width

/-- spec 064 FR4: a distance is not less than the smallest one in the direction that the original one has (`tt_instructing_glyphs#maintaining-minimum_distance`). -/
def smallest_distances : Bool :=
    let of (original distance : Int) := given (atLeast original distance)
    of 5 3 == some 64 && of 5 64 == some 64 && of 5 65 == some 65 && of 5 (-90) == some 64 && of (-5) 3 == some (-64) && of (-5) (-65) == some (-65) && of (-5) (-64) == some (-64) && of 0 3 == some 64 && of 0 (-3) == some 64

#guard smallest_distances

/-- spec 064 FR4: the byte of an exception: its high half is a size above the base, and its low half one of 16 steps, eight down and eight up (`tt_instructions#managing-exceptions`). -/
def bytes_of_exceptions : Bool :=
    let of (range : Nat) (argument : Int) (ppem : Rat := 9) (g : Graphics := {}) := given (exception? range argument) { at16 with ppemX := ppem, ppemY := ppem } { ready with graphics := g }
    (List.range 16).map (fun n => of 0 (n : Nat)) == [-64, -56, -48, -40, -32, -24, -16, -8, 8, 16, 24, 32, 40, 48, 56, 64].map (fun n => some (some n)) &&
    -- sizes from 9 to 24, from 25 to 40 and from 41 to 56, and a size between two pixels
    of 0 0x78 16 == some (some 8) && of 0 0x78 17 == some none && of 0 0xF8 24 == some (some 8) && of 1 0x08 25 == some (some 8) && of 1 0xF8 40 == some (some 8) && of 2 0x08 41 == some (some 8) && of 0 0x78 (31 / 2) == some (some 8) && of 0 0x78 (77 / 5) == some none &&
    -- a number of which only the low byte counts
    of 0 0x178 16 == some (some 8) && of 0 (-136) 16 == some (some 8) &&
    -- steps of a pixel, of a 64th, and of less: eight of 1/1024 of a pixel are half a 64th, and eight of 1/2048 are none
    of 0 0x0F 9 { deltaShift := 0 } == some (some 512) && of 0 0x08 9 { deltaShift := 6 } == some (some 1) && of 0 0x0F 9 { deltaShift := 10 } == some (some 1) && of 0 0x0E 9 { deltaShift := 10 } == some (some 0) && of 0 0x0F 9 { deltaShift := 11 } == some (some 0) &&
    of 0 0x08 20 { deltaBase := 20 } == some (some 8)

#guard bytes_of_exceptions

/-- spec 064 FR4: `SHC` moves the points of one contour but the reference point, and `SHZ` those of a zone (`tt_instructions#shift-contour-by-the-last-point`, `#shift-zone-by-the-last-pt`). Here point 1 was moved by 28, and point 4 by -20. -/
def shifts : Bool :=
    let one : List UInt8 := [0xB0, 1, 0x2F]
    moved at16 (one ++ [0xB0, 0, 0x35]) == some [(0, 28, 0, 1), (1, 128, 0, 1), (2, 128, 200, 1)] && moved at16 (one ++ [0xB0, 2, 0x35]) == none &&
    -- by rp2 in the zone of zp1, where it is the first point of the contour and the last one
    moved at16 [0xB0, 3, 0x12, 0xB1, 3, 30, 0x48, 0xB0, 1, 0x34] == some [(3, 30, 90, 1), (4, 70, 70, 1), (5, 50, 40, 1)] && moved at16 [0xB0, 5, 0x12, 0xB1, 5, 10, 0x48, 0xB0, 1, 0x34] == some [(3, -10, 90, 1), (4, 30, 70, 1), (5, 10, 40, 1)] &&
    -- the third of three contours begins behind the second one
    (after [0xB0, 1, 0x2F, 0xB0, 2, 0x35] at16 { ready with glyph := { ready.glyph with ends := #[1, 3, 5] } }).map (fun m => (List.range 6).map fun k => m.glyph.current[k]!.1) == some [0, 128, 100, 10, 78, 58] &&
    -- a reference point of the other zone is none of this one, so the point with its number moves as well: point 1 of zone 0 goes on by 20
    moved at16 [0xB0, 0, 0x16, 0xB1, 1, 20, 0x38, 0xB0, 1, 0x15, 0xB0, 1, 0x11, 0xB0, 0, 0x35] == some [(0, 20, 0, 1), (1, 120, 0, 1), (2, 120, 200, 1)] &&
    (moved at16 [0xB0, 0, 0x16, 0xB1, 1, 20, 0x38, 0xB0, 1, 0x11, 0xB0, 1, 0x37]).map (·.map (·.2.1)) == some [20, 120, 120, 30, 70, 50, 20, 148, 20, 20]

#guard shifts

/-- spec 064 FR4: `SHPIX` goes along the freedom vector by itself, whatever the projection vector is (`tt_instructions#shift-point-by-a-pixel-amount`): 20 along three and four fifths are 12 and 16, and 1 along one half is 1/2, which is 1. -/
def shifts_by_pixels : Bool :=
    let along (x y : List UInt8) (amount : UInt8) := moved at16 ([0xB9] ++ x ++ y ++ [0x0B, 0x02, 0xB1, 3, amount, 0x38])
    along [0x26, 0x66] [0x33, 0x33] 20 == some [(3, 22, 106, 3)] && along [0x40, 0x00] [0x00, 0x00] 1 == some [(3, 11, 90, 1)] && along [0x20, 0x00] [0x37, 0x6D] 1 == some [(3, 11, 91, 3)] && along [0x1F, 0xF0] [0x37, 0x76] 1 == some [(3, 10, 91, 3)] &&
    moved at16 [0xB0, 2, 0x17, 0xB2, 4, 3, 5, 0x38] == some [(3, 15, 90, 1), (4, 55, 70, 1)] &&
    -- 10,000 are as many along an axis
    moved at16 [0xB9, 0, 3, 0x27, 0x10, 0x38] == some [(3, 10010, 90, 1)] && moved at16 [0x00, 0xB9, 0, 3, 0x27, 0x10, 0x38] == some [(3, 10, 10090, 2)]

#guard shifts_by_pixels

/-- spec 064 FR4: `MIAP` and `MIRP` take the control value if it is as near as the cut-in, and the outline's distance beyond that (`tt_instructing_glyphs#the-control-value-cut-in`). Point 1 is at 100, and the value 0 is 64, 36 from it. -/
def control_values_that_are_near : Bool :=
    let with_ (cutIn : UInt8) (code : List UInt8) := moved at16 ([0xB0, cutIn, 0x1D, 0x19] ++ code)
    -- RTHG: 64 goes to 96 and 100 as well, so the values are told apart by ROFF
    let off (cutIn : UInt8) (code : List UInt8) := moved at16 ([0xB0, cutIn, 0x1D, 0x7A] ++ code)
    off 36 [0xB1, 1, 0, 0x3F] == some [(1, 64, 0, 1)] && off 35 [0xB1, 1, 0, 0x3F] == some [(1, 100, 0, 1)] && off 35 [0xB1, 1, 0, 0x3E] == some [(1, 64, 0, 1)] &&
    off 36 [0xB1, 1, 0, 0xE4] == some [(1, 64, 0, 1)] && off 35 [0xB1, 1, 0, 0xE4] == some [(1, 100, 0, 1)] && off 35 [0xB1, 1, 0, 0xE0] == some [(1, 64, 0, 1)] && with_ 36 [0xB1, 1, 0, 0x3F] == some [(1, 96, 0, 1)]

#guard control_values_that_are_near

/-- spec 064 FR4: the sign of a control value is that of the outline's distance, if `FLIPON` holds, and for a distance of 0 its own (`tt_instructing_glyphs#managing-the-direction-of-distances`). From point 1 at 100: point 4 is at 50 and point 2 at 100. -/
def signs_of_control_values : Bool :=
    let of (p value : UInt8) (flip : UInt8 := 0x4D) := moved at16 [flip, 0xB0, 1, 0x10, 0xB1, p, value, 0xE0]
    -- the values 3 and 2 are 40 and -64
    of 4 3 == some [(4, 60, 70, 1)] && of 4 2 == some [(4, 36, 70, 1)] && of 2 3 == some [(2, 140, 200, 1)] && of 2 2 == some [(2, 36, 200, 1)] && of 7 2 == some [(7, 164, 0, 1)] && of 7 3 == some [(7, 140, 0, 1)] &&
    of 4 3 0x4E == some [(4, 140, 70, 1)] && of 7 2 0x4E == some [(7, 36, 0, 1)] &&
    -- a value of 0 stays, and distances of one 64th have a sign
    (moved at16 [0xB1, 0, 0, 0x44, 0xB0, 1, 0x10, 0xB1, 4, 0, 0xE0]) == some [(4, 100, 70, 1)] && (moved at16 [0xB1, 0, 1, 0x44, 0xB0, 1, 0x10, 0xB1, 4, 0, 0xE0]) == some [(4, 99, 70, 1)] &&
    (moved at16 [0xB1, 4, 99, 0x48, 0xB0, 1, 0x10, 0xB1, 4, 3, 0xE0]) == some [(4, 60, 70, 1)] &&
    (moved at16 [0xB9, 0x00, 0x00, 0xFF, 0xFF, 0x44, 0xB0, 1, 0x10, 0xB1, 7, 0, 0xE0]) == some [(7, 101, 0, 1)]

#guard signs_of_control_values

/-- spec 064 FR4: the bits behind `MDRP` and `MIRP` (`tt_instructions#move-direct-relative-point`, `#move-indirect-relative-point`): the type of a distance, by which a device changes it, whether it is rounded, and whether it is at least the smallest one. -/
def bits_of_relative_moves : Bool :=
    let device : Env := { at16 with compensation := 10 }
    let at_ (code : List UInt8) := (moved device code).bind (·.head?) |>.map fun (_, x, _) => x
    -- point 4 is at 50 from point 0: 60 and 40 with the device, rounded 64
    [0xC0, 0xC1, 0xC2, 0xC3].map (fun (code : UInt8) => at_ [0xB0, 4, code]) == [some 50, some 40, some 60, some 50] && [0xC4, 0xC5, 0xC6, 0xC7].map (fun (code : UInt8) => at_ [0xB0, 5, code]) == [some 0, some 0, some 64, some 0] &&
    [0xE0, 0xE1, 0xE2, 0xE3].map (fun (code : UInt8) => at_ [0xB1, 4, 3, code]) == [some 40, some 30, some 50, some 40] && [0xE4, 0xE5, 0xE6, 0xE7].map (fun (code : UInt8) => at_ [0xB1, 4, 3, code]) == [some 64, some 0, some 64, some 64] &&
    [0xC8, 0xC9].map (fun (code : UInt8) => at_ [0xB0, 4, code]) == [some 64, some 64] && [0xE8, 0xE9].map (fun (code : UInt8) => at_ [0xB1, 4, 3, code]) == [some 64, some 64] &&
    -- absolute moves have a grey distance: point 1 is at 100, and the value 1 is 100
    at_ [0xB0, 1, 0x2F] == some 128 && at_ [0xB1, 1, 1, 0x3F] == some 128

#guard bits_of_relative_moves

/-- spec 064 FR4: a point of the twilight zone has its place in the original outline, too, by `SCFS` and by `MIAP`, which begins at the origin; one of the glyph keeps its own there (`tt_instructions#set-coordinate-from-the-stack-using-projection_vector-and-freedom_vector`). -/
def original_places : Bool :=
    -- SZP2[] with 0, SCFS[] of point 1 with 64, and GC[1]
    stack at16 [0xB0, 0, 0x15, 0xB1, 1, 64, 0x48, 0xB0, 1, 0x47] == some [64] && stack at16 [0xB1, 2, 130, 0x48, 0xB0, 2, 0x47] == some [100] &&
    -- SZPS[] with 0, and MIAP[0] of point 1 with the value 0, which is 64
    stack at16 [0xB0, 0, 0x16, 0xB1, 1, 0, 0x3E, 0xB0, 1, 0x47, 0x00, 0xB0, 1, 0x47] == some [0, 64]

#guard original_places

/-- spec 064 FR4: `ISECT` puts a point where two lines meet, and touches it in both directions, whatever the vectors are; for lines that go side by side it is in the middle of their four points (`tt_instructions#moves-point-p-to-the-intersection-of-two-lines`). -/
def meeting_lines : Bool :=
    let of (places : List Vector) (a₀ a₁ b₀ b₁ : UInt8) := (after [0x00, 0xB4, 4, a₀, a₁, b₀, b₁, 0x0F] at16 { ready with glyph := pointsAt (places ++ [(0, 0)]) }).map fun m => (m.glyph.current[4]!, m.glyph.touched[4]!)
    -- from (0, 0) to (100, 60) and from (0, 50) to (90, 20): 50, 30 is on the first at a half, and the lines meet at 53.57 and 32.14
    of [(0, 0), (100, 60), (0, 50), (90, 20)] 0 1 2 3 == some ((54, 32), (true, true)) && of [(0, 0), (100, 60), (0, 50), (90, 20)] 2 3 0 1 == some ((54, 32), (true, true)) &&
    of [(10, 20), (70, 20), (30, -40), (30, 100)] 0 1 2 3 == some ((30, 20), (true, true)) && of [(10, 20), (20, 20), (30, 50), (30, 100)] 0 1 2 3 == some ((30, 20), (true, true)) &&
    -- nearly side by side: 2 up for 1 across, and 40 for 29; and side by side, where a fourth of 102 is 25.5 and one of 226 is 56.5
    of [(1, 10), (21, 50), (30, 63), (59, 103)] 0 1 2 3 == some ((22, 52), (true, true)) && of [(1, 10), (21, 50), (30, 63), (50, 103)] 0 1 2 3 == some ((26, 57), (true, true)) && of [(0, 0), (0, 1), (1, 5), (1, 7)] 0 1 2 3 == some ((1, 3), (true, true)) &&
    of [(-1, -10), (-21, -50), (-30, -63), (-50, -103)] 0 1 2 3 == some ((-26, -57), (true, true))

#guard meeting_lines

/-- spec 064 FR4: `IP` keeps the proportion that a point has between two others, also beyond them; where these are at one place a point keeps its distance from the first (`tt_instructions#interpolate-point-by-the-last-relative-stretch`). -/
def proportions : Bool :=
    -- points 0 at 0, 1 at 100 and 7 at 128; 1 goes to 150
    let of (rp1 rp2 p : UInt8) := (moved at16 [0xB1, 1, 150, 0x48, 0xB0, rp1, 0x11, 0xB0, rp2, 0x12, 0xB0, p, 0x39]).bind (·.find? (·.1 == p.toNat)) |>.map fun (_, x, _) => x
    of 0 1 4 == some 75 && of 1 0 4 == some 75 && of 0 1 7 == some 192 && of 0 1 3 == some 15 && of 0 6 4 == some 50 && of 1 2 4 == some 100 &&
    -- 100 apart by one 64th: points 0 and 6 are at one place, and one of them goes on by 1
    (moved at16 [0xB1, 6, 1, 0x48, 0xB0, 0, 0x11, 0xB0, 6, 0x12, 0xB0, 4, 0x39]) == some [(4, 50, 70, 1), (6, 1, 0, 1)]

#guard proportions

/-- spec 064 FR4: `UTP` takes away that a point was touched, in the directions that the freedom vector has a part in (`tt_instructions#untouch-point`), and both interpolations are noted each by itself. -/
def untouched_points : Bool :=
    -- SHPIX of point 3 along both axes, then UTP along x, along y and at 45°
    let both : List UInt8 := [0xB1, 3, 0, 0x38, 0x04, 0xB1, 3, 0, 0x38]
    let of (code : List UInt8) := (after (both ++ code ++ [0xB0, 3, 0x29]) at16 ready).map (·.glyph.touched[3]!)
    of [0x05] == some (false, true) && of [0x04] == some (true, false) && of [0xB9, 0x20, 0x00, 0x20, 0x00, 0x0B] == some (false, false) && (after both at16 ready).map (·.glyph.touched[3]!) == some (true, true) &&
    [[0x31], [0x30], [0x31, 0x30], [0x30, 0x31], [0x30, 0x30], []].map (fun code => (after code at16 ready).map (·.interpolated)) == [some (true, false), some (false, true), some (true, true), some (true, true), some (false, true), some (false, false)]

#guard untouched_points

/-- spec 064 FR4: a program begins with nothing on the stack, no vector of a line and no interpolation, whatever the one before it has left (`ttch01#using-instructions`). -/
def beginnings : Bool :=
    let left : Machine := { ready with stack := [7, 8], height := 2, interpolated := (true, true), isLineProjection := true, calls := [{ back := {}, number? := none, own := { body := {}, last := 0 }, times := 1 }] }
    (match ((runProgram (.ofFile ⟨#[0x24]⟩)).run at16).run left with | .ok _ m => some (m.stack, m.height, m.interpolated, m.isLineProjection, m.calls.length) | .error .. => none) == some ([0], 1, (false, false), false, 0)

#guard beginnings

/-! ## Old fonts with ClearType -/

/-- spec 064 FR4: in an old font with ClearType `MSIRP` takes the distance of the outline when the one from the stack is further from it than the cut-in, which is 4 across; a distance of 0 in the outline is none to keep (`cleartype#msirp-and-cvt-cut-in`). Point 4 is at 50 from
point 0. -/
def distances_of_old_fonts : Bool :=
    let of (env : Env) (p distance : UInt8) (before : List UInt8 := []) := (moved env (before ++ [0xB1, p, distance, 0x3A])).bind (·.head?) |>.map fun (_, x, y, _) => (x, y)
    [45, 46, 50, 54, 55].map (of clear 4 ·) == [(50, 70), (46, 70), (50, 70), (54, 70), (50, 70)].map some && of at16 4 55 == some (55, 70) && of clear 4 55 [0xB1, 4, 3, 0x8E] == some (55, 70) &&
    -- point 6 is at 0, and point 8 at 300 up, which is not across the finer grid
    of clear 6 55 == some (55, 0) && of clear 8 55 [0x00] == some (0, 55) && of clear 4 45 [0xB0, 80, 0x1D] == some (45, 70) &&
    -- a distance of 1 in the outline is one: point 4 at 1 from point 5 at 49
    (moved clear [0xB0, 5, 0x10, 0xB1, 4, 90, 0x3A]) == some [(4, 50, 70, 1)]

#guard distances_of_old_fonts

/-- spec 064 FR4: the same for `MIRP` without rounding, whose cut-in counts in an old font across the finer grid (`cleartype#unrounded-mirp-and-cvt-cut-in`), and not in the other direction, in another font or without ClearType. The value 3 is 40, and point 4 is at 50. -/
def control_values_of_old_fonts : Bool :=
    let of (env : Env) (before : List UInt8 := []) := (moved env (before ++ [0xB1, 4, 3, 0xE0])).bind (·.head?) |>.map fun (_, x, y, _) => (x, y)
    of clear == some (50, 70) && of at16 == some (40, 70) && of clear [0xB1, 4, 3, 0x8E] == some (40, 70) && of clear [0x00] == some (50, 40) && of clear [0xB0, 160, 0x1D] == some (40, 70) && of clear [0xB0, 151, 0x1D] == some (50, 70)

#guard control_values_of_old_fonts

/-- spec 064 FR4: small steps of an old font with ClearType (`cleartype#deltap-and-shpix`): none goes across the finer grid; in the other direction a point that was touched there is moved, until both interpolations have run, and any point of a glyph that is made of others. -/
def small_steps_of_old_fonts : Bool :=
    let y (env : Env) (code : List UInt8) := (after code env ready).map fun m => m.glyph.current[3]!
    let step : List UInt8 := [0xB1, 3, 16, 0x38]
    let made : Env := { clear with program := .glyph true }
    -- point 3 is at (10, 90); MDAP[0] touches it
    let lying : Env := { clear with rendering := { clear.rendering with isVertical := true } }
    y clear step == some (10, 90) && y at16 step == some (26, 90) && y clear ([0xB1, 4, 3, 0x8E] ++ step) == some (26, 90) && y clear ([0x00] ++ step) == some (10, 90) && y clear ([0x00, 0xB0, 3, 0x2E] ++ step) == some (10, 106) &&
    y clear ([0xB0, 3, 0x2E, 0x00] ++ step) == some (10, 90) && y made ([0x00] ++ step) == some (10, 106) && y made step == some (10, 90) &&
    y clear ([0x00, 0xB0, 3, 0x2E, 0x30] ++ step) == some (10, 106) && y clear ([0x00, 0xB0, 3, 0x2E, 0x31] ++ step) == some (10, 106) && y clear ([0x00, 0xB0, 3, 0x2E, 0x30, 0x31] ++ step) == some (10, 90) && y made ([0x00, 0x30, 0x31] ++ step) == some (10, 106) &&
    -- across a grid that lies it is the other way round, and DELTAP1 is such a step, too
    y lying ([0x00] ++ step) == some (10, 90) && y lying ([0xB0, 3, 0x2E] ++ step) == some (26, 90) && y lying step == some (10, 90) &&
    -- a touch in the other direction is none
    y lying ([0x00, 0xB0, 3, 0x2E, 0x01] ++ step) == some (10, 90) &&
    y clear [0x00, 0xB0, 3, 0x2E, 0xB2, 0x78, 3, 1, 0x5D] == some (10, 98) && y clear [0x00, 0xB2, 0x78, 3, 1, 0x5D] == some (10, 90) &&
    -- a vector that leans goes across it, and a point that is not there is none
    y clear ([0xB0, 3, 0x2E, 0xB9, 0x26, 0x66, 0x33, 0x33, 0x0B] ++ step) == some (10, 90) && y clear [0x00, 0xB1, 99, 16, 0x38] == some (10, 90)

#guard small_steps_of_old_fonts

end Fonts.TrueType.RunTest
