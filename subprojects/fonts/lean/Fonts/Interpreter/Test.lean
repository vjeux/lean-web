import Fonts.FileTest
import Fonts.Interpreter.Fit

/-!
# Tests of the instructions

What the pages say in tables and examples, row by row.
-/

namespace Fonts.TrueType.Test

/-- spec 064 FR4: the tables of `tt_instructions#super-round` and `tt_instructions#threshold`: each period, phase and threshold of the byte of `SROUND`, with a
grid of one pixel. The period 3 is reserved. -/
theorem parts_of_rounding :
    let of (period phase threshold : Nat) := Rounding.ofByte? 64 (0x40 * period + 0x10 * phase + threshold)
    let grid : Rat := 64
    (List.range 4).map (fun n => (of n 0 0).map (·.period)) = [some (grid / 2), some grid, some (grid * 2), none] ∧
    (List.range 3).all (fun p => (List.range 4).map (fun n => (of p n 0).map (·.phase)) =
      let period := [grid / 2, grid, grid * 2][p]!
      [some 0, some (period / 4), some (period / 2), some (grid * 3 / 4)]) = true ∧
    (List.range 3).all (fun p => (List.range 16).map (fun n => (of p 0 n).map (·.threshold)) =
      let period := [grid / 2, grid, grid * 2][p]!
      some (period - 1) :: [-3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map fun (k : Int) => some ((k : Rat) / 8 * period)) = true := by
  decide +kernel

/-- spec 064 FR4: the example of `tt_instructions#super-round`: with 01:01:1000 the numbers from -0.25 to before 0.75 go to 0.25, those to before 1.75 to 1.25,
and so on. -/
theorem example_of_super_rounding :
    let r := (Rounding.ofByte? 64 0b01011000).get!
    ([0, 16, 47].map (r.apply 0 ·)) = [16, 16, 16] ∧ ([48, 80, 111].map (r.apply 0 ·)) = [80, 80, 80] ∧ [112, 175].map (r.apply 0 ·) = [144, 144] := by
  decide +kernel

/-- spec 064 FR4: a phase can be larger than the period: with 00:11:0001 the round values are 16, 48, 80 and so on, and a small number goes to the first one, which is
the nearest to 0, and not to the phase (`tt_instructions#super-round`). -/
theorem a_phase_above_the_period :
    let r := (Rounding.ofByte? 64 0b00110001).get!
    (r.period, r.phase) = (32, 48) ∧ [0, 27, 28, 59, 60, 91, 92].map (r.apply 0 ·) = [16, 16, 16, 16, 48, 48, 80] ∧ [-27, -60].map (r.apply 0 ·) = [-16, -48] := by
  decide +kernel

/-- spec 064 FR4: the three words of the table in `tt_instructions#scan-conversion-control`: never, always, and for a glyph that is rotated and has less than
16 pixels for an em. A threshold of 0 is never, whatever the other bits say, and one of FF is always. -/
theorem examples_of_dropout_control :
    let on := Scan.isDropoutOn
    [1, 9, 300].all (fun ppem => !on 0x0000 ppem true true && on 0x01FF ppem false false) = true ∧
    on 0x0A10 12 true false = true ∧ on 0x0A10 12 false true = false ∧ on 0x0A10 17 true false = false ∧
    on 0x0200 12 true false = false ∧ on 0x0600 12 true true = false ∧ on 0x00FF 300 false false = true ∧ on 0x38FF 300 false false = true := by
  decide +kernel

/-- What a program leaves on the stack, its top first. -/
def leaves (code : List UInt8) (env : Env := {}) (m : Machine := {}) : Option (List Int) :=
  match ((runProgram (.ofFile ⟨code.toArray⟩)).run env).run m with
  | .ok _ m => some m.stack
  | .error _ _ => none

/-- spec 064 FR4: the example of `tt_instructions#logical-functions` and those of the instructions beside it: the last number is compared to the one before it. -/
theorem examples_of_numbers :
    -- PUSHB[1] 3 5, then LT, GT, LTEQ, SUB, MAX; and MUL and DIV of 26.6 numbers
    [0x50, 0x52, 0x51, 0x61, 0x8B].map (fun i => leaves [0xB1, 3, 5, i]) = [some [1], some [0], some [1], some [-2], some [5]] ∧
    leaves [0xB1, 128, 96, 0x63] = some [192] ∧ leaves [0xB1, 192, 128, 0x62] = some [96] ∧ leaves [0xB1, 1, 0, 0x62] = none ∧
    -- the ceiling and the floor of -0.8 and 15.3
    [0x67, 0x66].map (fun i => leaves [0xB0, 51, 0x65, i]) = [some [0], some [-64]] ∧ [0x67, 0x66].map (fun i => leaves [0xB8, 3, 0xD3, i]) = [some [1024], some [960]] := by
  decide +kernel

/-- spec 064 FR4: the example of `tt_instructions#loop-and-call-function`: a function of the font program that runs five times, and the ways through a test
(`tt_instructions#if-test`) and a jump (`tt_instructions#jump-relative-on-true`). -/
theorem examples_of_control :
    -- PUSHB 1 1, FDEF 17 { DUP ADD } ENDF, then LOOPCALL five times: 1 doubled five times
    leaves [0xB0, 1, 0xB0, 17, 0x2C, 0x20, 0x60, 0x2D, 0xB1, 5, 17, 0x2A] { numFunctions := 18 } = some [32] ∧
    [0, 1].map (fun (e : UInt8) => leaves [0xB0, e, 0x58, 0xB0, 7, 0x1B, 0xB0, 9, 0x59]) = [some [9], some [7]] ∧
    -- the offset counts from the jump itself: over the POP behind it
    [0, 1].map (fun (e : UInt8) => leaves [0xB2, 8, 2, e, 0x78, 0x21]) = [some [], some [8]] := by
  decide +kernel

/-- spec 064 FR4: the example of `tt_instructions#example-of-delta-exceptions`: the byte 56 moves point 15 by an eighth of a pixel at 12 pixels for an em, and
at no other size. -/
theorem example_of_an_exception :
    let z : Zone := { original := .replicate 16 (0, 0), current := .replicate 16 (0, 0), touched := .replicate 16 (false, false), isOn := .replicate 16 true }
    let moved (ppem : Rat) : Option Vector := match ((runProgram (.ofFile ⟨#[0xB2, 56, 15, 1, 0x5D]⟩)).run { program := .glyph false, ppemX := ppem, ppemY := ppem }).run { glyph := z } with
      | .ok _ m => m.glyph.current[15]?
      | .error _ _ => none
    moved 12 = some (8, 0) ∧ moved 11 = some (0, 0) := by
  decide +kernel

/-! ## Definitions and points -/

/-- What is left after a program: its machine. -/
def after (code : List UInt8) (env : Env := {}) (m : Machine := {}) : Option Machine :=
  match ((runProgram (.ofFile ⟨code.toArray⟩)).run env).run m with
  | .ok _ m => some m
  | .error _ _ => none

/-- Points of a glyph where they are, all on the curve. -/
def pointsAt (places : List Vector) : Zone :=
  { original := places.toArray, current := places.toArray, touched := .replicate places.length (false, false), isOn := .replicate places.length true, ends := #[places.length - 1] }

/-- spec 064 FR4: `ENDF` ends a definition wherever it stands, also inside of a test that is still open there (`tt_instructions#end-function-definition`), and
not where it is a number of the stream. The function 0 is `DUP IF DUP` here, and the function 1 pushes the code of `ENDF`. -/
theorem the_end_of_a_definition :
    leaves [0xB0, 0, 0x2C, 0x20, 0x58, 0x20, 0x2D, 0xB1, 7, 0, 0x2B] { numFunctions := 1 } = some [7, 7] ∧
    leaves [0xB1, 0, 1, 0x2C, 0xB0, 0x2D, 0x2D, 0x2B] { numFunctions := 2 } = none ∧
    leaves [0xB0, 1, 0x2C, 0xB0, 0x2D, 0x2D, 0xB0, 1, 0x2B] { numFunctions := 2 } = some [0x2D] := by
  decide +kernel

/-- spec 064 FR4: a control value that is near to the value for one width gives way to that, whatever the outline has, also where both are the same
(`tt_instructions#move-indirect-relative-point`): with a width of 100, and a cut-in of 10 for it, a point that is 300 away goes to 100 for the values 99, 100
and 101. A value of 150 is not near, and too far from the 300 of the outline. -/
theorem one_width_for_all :
    let env : Env := { program := .glyph false, unitsPerEm := 64, ppemX := 1, ppemY := 1 }
    let graphics : Graphics := { singleWidthCutIn := 10, singleWidthValue := 100, rounding? := none }
    let place (value : Int) : Option Int := do
      -- MIRP[00100] of point 1 with the control value 0
      let m ← after [0xB1, 1, 0, 0xE4] env { glyph := pointsAt [(0, 0), (300, 0)], controlValues := #[value], graphics }
      return (← m.glyph.current[1]?).1
    [99, 100, 101].map place = [some 100, some 100, some 100] ∧ place 150 = some 300 := by
  decide +kernel

/-- The unit vector at 45°. -/
def slanted : Vector := (0x2D41, 0x2D41)

/-- spec 064 FR4: a point of the twilight zone begins as far from the reference point as the number says, on the projection vector, also when it moves along
another one. For `MSIRP` with 128 both measures of its distance say 128 then, and `MIAP` puts one at its control value: the cut-in compares that with itself. -/
theorem points_of_the_twilight_zone :
    let env : Env := { program := .glyph false }
    let graphics : Graphics := { freedom := (0x4000, 0), projection := slanted, zp0 := 0, zp1 := 0 }
    let zone := Zone.twilight 2
    -- MSIRP[0] of point 1 with 128, then MD[0] and MD[1] from point 1 to point 0
    (after [0xB1, 1, 128, 0x3A, 0xB1, 0, 1, 0x49, 0xB1, 0, 1, 0x4A] env { twilight := zone, graphics }).map (·.stack) = some [-128, -128] ∧
    -- MIAP[1] of point 0 with the control value 640, then GC[0]
    (after [0xB1, 0, 0, 0x3F, 0xB0, 0, 0x46] env { twilight := zone, graphics := { graphics with zp2 := 0 }, controlValues := #[640] }).map (·.stack) = some [640] := by
  decide +kernel

/-- spec 064 FR4, FR10: a range of points that the zone does not have ends at the first number without a point, whatever its end is
(`tt_instructions#flip-range-off`). -/
theorem a_range_without_an_end :
    let flipped (code : List UInt8) := (after code { program := .glyph false } { glyph := pointsAt [(0, 0), (1, 0), (2, 0)] }).map (·.glyph.isOn)
    flipped [0xB1, 1, 2, 0x82] = some #[true, false, false] ∧
    -- the highest number that there is, 2147483647: 0x7FFF * 65536 + 65535
    flipped [0xB9, 0, 0, 0x7F, 0xFF, 0x82] = none := by
  decide +kernel

/-- spec 064 FR4: with ClearType an old font has another cut-in while its function of diagonal strokes runs, and its own again behind that
(`cleartype#diagonal-stroke-function`). -/
theorem the_cut_in_of_diagonals :
    let env : Env := { program := .glyph false, rendering := { isClearType := true } }
    let own (known? : Option Known) : Option Int :=
      match ((controlValueCutIn).run env).run { calls := [{ back := {}, number? := some 58, body := {}, times := 1, known? }], graphics := { projection := (0, 0x4000) } } with
      | .ok x _ => some x
      | .error _ _ => none
    own none = some 68 ∧ own (some .diagonal) = some 0 := by
  decide +kernel

/-! ## Sizes and glyphs -/

open FileTest

/-- A font with these programs and one glyph beside the empty one, a triangle with a program of its own; an em has 64 units. `maxp` is of version 1 and gives four functions, four places in the
storage and four points in the twilight zone. -/
def fontOf (font control glyph : List UInt8) (hasProfile : Bool := true) : ByteArray :=
  let own : List UInt8 := words [1, 0, 0, 32, 64, 2, glyph.length] ++ glyph ++ [0x31, 0x33, 0x27, 32, 32, 64]
  let own := if own.length % 2 = 0 then own else own ++ [0]
  fontFile 0x00010000 [
    ("cvt ", words [64, 32]), ("fpgm", font), ("glyf", own), ("head", headTable 64 100), ("hhea", metricsHeader 1), ("hmtx", words [40, 0, 0]), ("loca", words [0, 0, own.length / 2]),
    ("maxp", if hasProfile then words [1, 0, 2, 3, 1, 0, 0, 2, 4, 4, 4, 0, 16, 0, 0, 0] else words [0, 0x5000, 2]), ("prep", control)]

/-- The font at a size after its programs. -/
def hinted (data : ByteArray) (options : FitOptions) : Read Hinting := do
  let some h ← Hinting.of? (← Font.ofFile data) #[] options | throw "no outlines"
  return h

/-- The numbers of the storage after a glyph was fitted, for a program that writes them. -/
def storageOf (data : ByteArray) (options : FitOptions) : Option (List (Option Int)) :=
  (do let h ← hinted data options; let (_, m) ← h.glyph 100 [] 1 h.machine; return m.storage.toList : Read _).toOption

/-- spec 064 FR4: the font program runs without a size: `MPPEM` is 0 there and its control values are 0, and in the other programs both are there
(`ttch01#the-font-program`). A font whose `maxp` has no profile has a size, too. -/
theorem sizes_of_programs :
    -- each program writes MPPEM[]; the font program into place 0, the one for control values into 1, that of the glyph into 2
    let write (place : UInt8) : List UInt8 := [0xB0, place, 0x4B, 0x42]
    let options (ppem : Rat) : FitOptions := { ppemX := ppem, ppemY := ppem }
    storageOf (fontOf (write 0) (write 1) (write 2)) (options 20) = some [some 0, some 20, some 20, none] ∧
    -- the control value 0 in the font program and in the other one
    storageOf (fontOf [0xB1, 0, 0, 0x45, 0x42] [0xB1, 1, 0, 0x45, 0x42] []) (options 20) = some [some 0, some 1280, none, none] ∧
    (do let h ← hinted (fontOf [] [] [] false) (options 20); return (h.env.ppemX, (← h.fit 1).1.advances.1) : Read (Rat × Rat)).toOption = some (20, 25 / 2) := by
  decide +kernel

/-- spec 064 FR4: every glyph has its own work, and begins with the storage of the control value program, while the points of the twilight zone stay as the glyph
before left them (`ttch01#glyph-programs-and-persistence:2`). -/
theorem one_glyph_after_the_other :
    -- the glyph adds 1 to place 0, and moves point 0 of the twilight zone by 64 with SHPIX
    let program : List UInt8 := [0xB1, 0, 0, 0x43, 0xB0, 64, 0x60, 0x42, 0xB0, 0, 0x16, 0xB1, 0, 64, 0x38]
    let state (n : Nat) : Read (Option Int × Vector × Nat) := do
      let h ← hinted (fontOf [] [0xB1, 0, 5, 0x42] program) { ppemX := 20, ppemY := 20, work := 200 }
      let last ← (List.range n).foldlM (init := h) fun h _ => (·.2) <$> h.fit 1
      return (((last.machine.storage[0]?).join), last.machine.twilight.current[0]!, last.machine.work)
    (state 1).toOption.map (fun s => (s.1, s.2.1)) = some (some 5, (64, 0)) ∧ (state 9).toOption.map (fun s => (s.1, s.2.1)) = some (some 5, (576, 0)) ∧
    (state 1).toOption.map (·.2.2) = (state 9).toOption.map (·.2.2) := by
  decide +kernel

/-- spec 064 FR4: a glyph without a program has the scan converter that the control value program chose, and the default one where that program says that its values
do not count (`tt_instructions#instruction-execution-control`). -/
theorem scan_converters_of_glyphs :
    -- SCANCTRL 511 and SCANTYPE 5, and INSTCTRL 2 with the selector 2
    let control : List UInt8 := [0xB8, 1, 0xFF, 0x85, 0xB0, 5, 0x8D]
    let words (control glyph : List UInt8) : Option (Nat × Nat) :=
      (do let h ← hinted (fontOf [] control glyph) { ppemX := 20, ppemY := 20 }; let (g, _) ← h.fit 1; return (g.scanControl, g.scanType) : Read _).toOption
    [[], [0xB0, 0, 0x21]].map (words control) = [some (511, 5), some (511, 5)] ∧
    [[], [0xB0, 0, 0x21]].map (words (control ++ [0xB1, 2, 2, 0x8E])) = [some (0, 0), some (0, 0)] := by
  decide +kernel

/-- spec 064 FR4: a function that the control value program defines at one size, and no more at another one, stays defined (`ttch01#the-control-value-program`). -/
theorem functions_of_another_size :
    -- at 10 pixels function 0 becomes one that pushes 9; the font program has one that pushes 7
    let control : List UInt8 := [0x4B, 0xB0, 10, 0x54, 0x58, 0xB0, 0, 0x2C, 0xB0, 9, 0x2D, 0x59]
    let answer (sizes : List Rat) : Option Int := (do
      let f ← Font.ofFile (fontOf [0xB0, 0, 0x2C, 0xB0, 7, 0x2D] control [0xB1, 1, 0, 0x2B, 0x42])
      let some h ← Hinting.start? f #[] | throw "no outlines"
      let h ← sizes.foldlM (init := h) fun h size => h.atSize { ppemX := size, ppemY := size }
      let (_, m) ← h.glyph 100 [] 1 h.machine
      return (m.storage[1]?).join : Read _).toOption.join
    answer [20] = some 7 ∧ answer [10] = some 9 ∧ answer [10, 20] = some 9 := by
  decide +kernel

/-- spec 064 FR4: with ClearType the advance width is a whole number of pixels, or a sixteenth of one where glyphs stand between pixels, whose point nothing moves
then; with compatible widths it is that of black and white (`cleartype#compatible-width-cleartype-selector-bit-7-return-bit-14`,
`tt_instructions#get-information`). -/
theorem advances_with_cleartype :
    -- the glyph moves the point of its advance, the fourth from the end, by 64/64 and more: SHPIX of point 4 by 70
    let move : List UInt8 := [0xB1, 4, 70, 0x38]
    -- without ClearType only: GETINFO 64 is 0 there
    let old : List UInt8 := [0xB0, 64, 0x88, 0x5C, 0x58] ++ move ++ [0x59]
    let native : List UInt8 := [0xB1, 4, 3, 0x8E]
    let width (program : List UInt8) (rendering : Rendering) : Option Rat :=
      (do let some h ← Fitter.of? (← Font.ofFile (fontOf [] native program)) #[] { ppemX := 21, ppemY := 21, rendering } | throw "no outlines"
          return (← h.fit 1).1.advances.1 : Read _).toOption
    -- 40 units are 13 1/8 pixels
    width [] {} = some (105 / 8) ∧ width [] { isClearType := true } = some 13 ∧ width [] { isClearType := true, isSubpixelPositioned := true } = some (105 / 8) ∧
    width move {} = some (455 / 32) ∧ width move { isClearType := true } = some 14 ∧ width move { isClearType := true, isSubpixelPositioned := true } = some (105 / 8) ∧
    width old { isClearType := true } = some 13 ∧ width old { isClearType := true, hasCompatibleWidths := true } = some (455 / 32) := by
  decide +kernel

end Fonts.TrueType.Test
