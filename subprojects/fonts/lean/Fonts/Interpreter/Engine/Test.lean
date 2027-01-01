import Fonts.Interpreter.Engine.Fit
import Fonts.Interpreter.Test
import Fonts.Rules.Test

/-!
# Tests of the instructions as engines do them

`compare hinting` holds them against FreeType and skrifa themselves. Here is a case for each thing that these do otherwise than the pages (`docs/disagreements.md`), and that they do the rest as the pages say.
-/

namespace Fonts.TrueType.Engine.Test

open Fonts.TrueType.Test

def byEngine (numbers : Fonts.Rounding) (env : Env) (code : List UInt8) : Option Behind := match execute (.ofFile ⟨code.toArray⟩) { env with numbers } { ready with kept.isBackward := env.rendering.isClearType } with
  | (none, m) => some (behind m)
  | (some _, _) => none

/-- spec 064 FR4: both engines do what the pages say in the cases of `Fonts.TrueType.Test`, but for `SDPVTL`, whose vector can be a step beside, `SHZ`, and `DEBUG` in FreeType. -/
def cases_of_the_pages : Bool :=
  cases.all fun (i, env, code, left) => [.SDPVTL, .SHZ].contains i || (i = .DEBUG || byEngine .freeType env code = some left) && byEngine .skrifa env code = some left

#guard cases_of_the_pages

/-- spec 064 FR4: what skrifa counts besides for one program, each instruction that it goes over in a test, with the `ELSE` or `EIF` at the end of them and not with the numbers behind one. -/
def instructions_that_are_passed_over : Bool :=
  let passed (code : List UInt8) := (execute (.ofFile ⟨code.toArray⟩) { at16 with numbers := .skrifa } ready).2.kept.skips
  passed [0xB0, 0, 0x58, 0x21, 0xB0, 0x59, 0x59] == 3 && passed [0xB0, 1, 0x58, 0x1B, 0x21, 0x59, 0xB0, 0, 0x58, 0x59] == 3 && passed [0xB0, 1, 0x58, 0x59] == 0

#guard instructions_that_are_passed_over

/-- spec 064 FR4: an engine has place for so many numbers on the stack, here for 100, and one more stops the program; on the pages it has no end. -/
def places_of_the_stack : Bool :=
  let pushed (count : UInt8) : List UInt8 := [0x40, count] ++ List.replicate count.toNat 7
  let height (numbers : Fonts.Rounding) (count : UInt8) := (byEngine numbers at16 (pushed count)).map (·.stack.length)
  [height .freeType 100, height .freeType 101, height .skrifa 100, height .skrifa 101] == [some 100, none, some 100, none] && (byPages at16 (pushed 101)).map (·.stack.length) == some 101

#guard places_of_the_stack

def old : Env := { at16 with rendering := { version := 35 } }
def variedOld : Env := { varied with rendering := { version := 35 } }
def stripes : Env := { at16 with rendering := { version := 40, isClearType := true } }

/-- Programs of which FreeType, or skrifa, or both, make something else than the pages: what these say, what FreeType does, and what skrifa does. -/
def otherwise : List (Instruction × Env × List UInt8 × Option Behind × Option Behind × Option Behind) := [
  (.RCVT, at16, [0xB0, 9, 0x45], none, some { stack := [0] }, some { stack := [0] }),
  (.RS, at16, [0xB0, 9, 0x43], none, some { stack := [0] }, some { stack := [0] }),
  (.ADD, at16, [0xB0, 5, 0x60], none, some { stack := [0] }, some { stack := [5] }),
  (.MDAP, at16, [0xB1, 1, 99, 0x2F, 0xB0, 1, 0x3C], none, some { stack := [1], moved := [(1, 0, 0, 1)] }, none),
  (.ALIGNRP, at16, [0xB0, 99, 0x3C, 0xB0, 7], none, some { stack := [7] }, none),
  (.MSIRP, at16, [0xB1, 99, 30, 0x3B, 0xB0, 7], none, some { stack := [7] }, some { stack := [7] }),
  (.IP, at16, [0xB0, 99, 0x12, 0xB1, 7, 4, 0x39], none, some { stack := [7], moved := [(4, 25, 70, 1)] }, some { stack := [4, 7] }),
  (.DUP, at16, [0x20], none, some { stack := [0, 0] }, some { stack := [0] }),
  (.SCFS, at16, [0x02, 0xB1, 1, 64, 0x48], some { moved := [(1, 164, 0, 1)] }, some {}, some { moved := [(1, 164, 0, 1)] }),
  (.SPVFS, at16, [0x00, 0xB1, 0, 0, 0x0A, 0x0C], some { stack := [0, 16384] }, some { stack := [16384, 0] }, some { stack := [16384, 0] }),
  (.SDPVTL, at16, [0xB0, 0, 0x16, 0xB1, 1, 40, 0x38, 0xB1, 1, 2, 0x87, 0x0C], some { stack := [16384, 0], twilight := [(1, 40, 0, 1)] }, some { stack := [0, 16384], twilight := [(1, 40, 0, 1)] }, some { stack := [16384, 0], twilight := [(1, 40, 0, 1)] }),
  (.S45ROUND, at16, [0xB0, 0x44, 0x77, 0xB0, 90, 0x68], some { stack := [45] }, some { stack := [90] }, some { stack := [90] }),
  (.SROUND, at16, [0xB0, 0xC8, 0x76, 0xB0, 97, 0x68], none, some { stack := [128] }, some { stack := [128] }),
  (.ALIGNPTS, at16, [0xB1, 4, 1, 0x38, 0xB1, 3, 4, 0x27], some { moved := [(3, 30, 90, 1), (4, 30, 70, 1)] }, some { moved := [(3, 30, 90, 1), (4, 31, 70, 1)] }, some { moved := [(3, 30, 90, 1), (4, 31, 70, 1)] }),
  (.ALIGNPTS, at16, [0xB0, 0, 0x13, 0xB1, 1, 2, 0x27], some { moved := [(2, 50, 200, 1)], twilight := [(1, 50, 0, 1)] }, some { moved := [(1, 50, 0, 1)], twilight := [(2, 50, 0, 1)] }, some { moved := [(1, 50, 0, 1)], twilight := [(2, 50, 0, 1)] }),
  (.FLIPPT, at16, [0xB0, 0, 0x13, 0xB0, 2, 0x80], some { twilight := [(2, 0, 0, 0)] }, some { moved := [(2, 100, 200, 0)], off := [2] }, some { moved := [(2, 100, 200, 0)], off := [2] }),
  (.IUP, at16, [0xB0, 1, 0x2F, 0xB0, 1, 0x35, 0xB0, 3, 0x29, 0xB0, 4, 0x29, 0x31], some { moved := [(0, 28, 0, 0), (1, 128, 0, 1), (2, 128, 200, 0), (3, 38, 90, 0), (4, 78, 70, 0), (5, 58, 40, 1)] }, some { moved := [(0, 28, 0, 0), (1, 128, 0, 1), (2, 128, 200, 0), (3, 66, 90, 0), (4, 106, 70, 0), (5, 58, 40, 1)] }, some { moved := [(0, 28, 0, 0), (1, 128, 0, 1), (2, 128, 200, 0), (3, 66, 90, 0), (4, 106, 70, 0), (5, 58, 40, 1)] }),
  (.IUP, at16, [0xB0, 1, 0x2F, 0xB0, 0, 0x15, 0x31], none, some { moved := [(0, 28, 0, 0), (1, 128, 0, 1), (2, 128, 200, 0)] }, some { moved := [(0, 28, 0, 0), (1, 128, 0, 1), (2, 128, 200, 0)] }),
  (.SHZ, at16, [0xB0, 1, 0x2F, 0xB0, 0, 0x15, 0xB0, 1, 0x37], some { moved := [(0, 28, 0, 1), (1, 128, 0, 1), (2, 128, 200, 1), (3, 38, 90, 1), (4, 78, 70, 1), (5, 58, 40, 1), (6, 28, 0, 1), (7, 156, 0, 1), (8, 28, 300, 1), (9, 28, -20, 1)] }, some { moved := [(0, 28, 0, 0), (1, 128, 0, 1), (2, 128, 200, 0), (3, 38, 90, 0), (4, 78, 70, 0), (5, 58, 40, 0)] }, some { moved := [(1, 128, 0, 1)], twilight := [(0, 28, 0, 0), (1, 28, 0, 0), (2, 28, 0, 0), (3, 28, 0, 0)] }),
  (.MIRP, at16, [0xB1, 0, 2, 0xE0], some { moved := [(0, -64, 0, 1)] }, some { moved := [(0, 64, 0, 1)] }, some { moved := [(0, 64, 0, 1)] }),
  (.MIRP, at16, [0xB9, 0x00, 0x01, 0xFF, 0xFF, 0xE0], none, some { moved := [(1, 0, 0, 1)] }, some { moved := [(1, 0, 0, 1)] }),
  (.MIRP, at16, [0xB0, 0, 0x13, 0xB0, 10, 0x1D, 0xB1, 1, 3, 0xE4], some { moved := [(1, 128, 0, 1)] }, some { moved := [(1, 64, 0, 1)] }, some { moved := [(1, 64, 0, 1)] }),
  (.ISECT, at16, [0xB1, 3, 88, 0x38, 0xB4, 4, 1, 2, 2, 3, 0x0F], some { moved := [(3, 98, 90, 1), (4, 100, 200, 3)] }, some { moved := [(3, 98, 90, 1), (4, 99, 122, 3)] }, some { moved := [(3, 98, 90, 1), (4, 99, 122, 3)] }),
  (.MPS, old, [0x4C], some { stack := [768] }, some { stack := [16] }, some { stack := [768] }),
  (.GETINFO, variedOld, [0xB0, 8, 0x88], some { stack := [0] }, some { stack := [1024] }, some { stack := [1024] }),
  (.GETINFO, stripes, [0xB8, 0x04, 0x40, 0x88], some { stack := [8192] }, some { stack := [139264] }, some { stack := [139264] }),
  (.GETVARIATION, variedOld, [0x91], none, some { stack := [-8192, 16384] }, some { stack := [-8192, 16384] }),
  (.GETVARIATION, varied, [0x92], none, some { stack := [17] }, some { stack := [17] }),
  (.GETVARIATION, varied, [0xB0, 7, 0xB0, 8, 0x7F], none, some { stack := [7] }, some { stack := [8, 7] }),
  (.NROUND, at16, [0x6C], none, some { stack := [0] }, some {}),
  (.SDS, at16, [0xB0, 7, 0x5F], some {}, none, none),
  (.CINDEX, at16, [0xB1, 7, 0, 0x25], none, some { stack := [0, 7] }, some { stack := [0, 7] }),
  (.MINDEX, at16, [0xB1, 7, 0, 0x26], none, some { stack := [7] }, some { stack := [0] }),
  (.JMPR, at16, [0xB1, 7, 0, 0x1C], some {}, some {}, none),
  (.JMPR, at16, [0xB0, 7, 0xB8, 0xFF, 0x00, 0x1C], none, none, some { stack := [7] }),
  (.JMPR, before, [0xB0, 1, 0x2C, 0xB0, 99, 0x1C, 0x2D, 0xB0, 1, 0x2B], none, none, some {}),
  (.MDAP, stripes, [0xB0, 3, 0x2F], some { moved := [(3, 12, 90, 1)] }, some { moved := [(3, 10, 90, 1)] }, some { moved := [(3, 10, 90, 1)] }),
  (.MDAP, stripes, [0xB1, 4, 3, 0x8E, 0xB0, 3, 0x2F], some { moved := [(3, 12, 90, 1)] }, some { moved := [(3, 10, 90, 1)] }, some { moved := [(3, 0, 90, 1)] }),
  (.MDRP, stripes, [0xB1, 4, 3, 0x8E, 0xB0, 3, 0xCC], some { moved := [(3, 32, 90, 1)] }, some { moved := [(3, 32, 90, 1)] }, some { moved := [(3, 64, 90, 1)] }),
  (.IUP, stripes, [0x00, 0xB0, 3, 0x2F, 0x30, 0x31, 0xB0, 4, 0x2F], some { moved := [(3, 10, 64, 2), (4, 50, 64, 2), (5, 30, 14, 0)] }, some { moved := [(3, 10, 64, 2), (4, 50, 44, 2), (5, 30, 14, 0)] }, some { moved := [(3, 10, 64, 2), (4, 50, 44, 2), (5, 30, 14, 0)] }),
  (.DEBUG, at16, [0xB1, 7, 8, 0x4F], some { stack := [7] }, none, some { stack := [7] })]

set_option maxRecDepth 20000 in
/-- spec 064 FR4: what engines do otherwise than the pages, a case for each line of `docs/disagreements.md`. -/
theorem cases_of_engines :
    otherwise.all (fun (_, env, code, pages, one, other) => byPages env code = pages ∧ byEngine .freeType env code = one ∧ byEngine .skrifa env code = other ∧ (one ≠ pages ∨ other ≠ pages)) = true := by
  decide +kernel

/-! ## Sizes and glyphs -/

/-- Glyph 1 of a font after its programs, asked for so many times, and the font behind that. -/
def fitted (numbers : Fonts.Rounding) (data : ByteArray) (options : FitOptions) (count : Nat := 1) : Option (FittedGlyph × Fitter) := (do
  let some h ← Fitter.of? (← Font.ofFile data) #[] numbers options | throw "no outlines"
  (List.range (count - 1)).foldlM (init := ← h.fit 1) fun (_, h) _ => h.fit 1 : Read _).toOption

/-- spec 064 FR4: both engines run the font program for each size, which it knows. FreeType keeps nothing of it but functions, and skrifa all. -/
theorem font_programs_of_engines :
    let write (place : UInt8) : List UInt8 := [0xB0, place, 0x4B, 0x42]
    let storage (numbers : Fonts.Rounding) := (fitted numbers (fontOf (write 0) (write 1) (write 2)) { ppemX := 20, ppemY := 20 }).map (·.2.machine.storage.toList)
    storage .freeType = some [none, some 20, none, none] ∧ storage .skrifa = some [some 20, some 20, none, none] := by
  decide +kernel

/-- spec 064 FR4: a glyph whose program cannot go on keeps what it has done by then, while one of the pages is a fault; a control value program that cannot go on leaves no glyph. -/
def broken_programs_of_engines : Bool :=
  -- MDAP[1] of point 1, then a code that no instruction has
  let broken := fontOf [] [] [0xB0, 1, 0x2F, 0x28]
  let options : FitOptions := { ppemX := 21, ppemY := 21 }
  let places (numbers : Fonts.Rounding) := (fitted numbers broken options).map (·.1.zone.current.toList.take 3)
  places .freeType == some [(0, 0), (704, 0), (0, 1344)] && places .skrifa == places .freeType && ((hinted broken options).toOption.bind fun h => (h.fit 1).toOption).isNone &&
  [Fonts.Rounding.freeType, .skrifa].all fun numbers => (fitted numbers (fontOf [] [0x28] []) options).isNone

#guard broken_programs_of_engines

/-- spec 064 FR4: an advance has whole pixels before the program of a glyph and behind it; what the program does with it counts for nothing in an old font with ClearType. -/
def advances_of_engines : Bool :=
  -- 40 units are 13 1/8 pixels; the glyph moves the point of its advance by 70/64
  let move : List UInt8 := [0xB1, 4, 70, 0x38]
  let width (numbers : Fonts.Rounding) (control glyph : List UInt8) (rendering : Rendering) : Option Rat :=
    (fitted numbers (fontOf [] control glyph) { ppemX := 21, ppemY := 21, rendering }).map (·.1.advances.1)
  let grays : Rendering := { version := 40, isClearType := true, isGrayClearType := true }
  [Fonts.Rounding.freeType, .skrifa].all fun numbers =>
    [width numbers [] [] {}, width numbers [] move {}, width numbers [] move grays, width numbers [0xB1, 4, 3, 0x8E] move grays] == [some 13, some 14, some 13, some 14]

#guard advances_of_engines

/-- spec 064 FR4: a glyph begins at its left side, which both engines take from the place of each point: with 64 bits in FreeType, and in skrifa with 32, so that a point that is too far from it comes out on the other side. -/
def far_sides_of_engines : Bool :=
  -- 32767 · 32767 / 64 · 8192 / 64 are 2^31 - 2^17: point 1 goes there, and the point of the left side as far in the other direction
  let far : List UInt8 := [0xB9, 0x7F, 0xFF, 0x7F, 0xFF, 0x63, 0xB8, 0x20, 0x00, 0x63]
  let program := [0xB0, 1] ++ far ++ [0x48, 0xB0, 3] ++ far ++ [0x65, 0x48]
  let places (numbers : Fonts.Rounding) := (fitted numbers (fontOf [] [] program) { ppemX := 16, ppemY := 16 }).map fun (g, _) => g.points.toList.map (·.1)
  places .freeType == some [2147352576, 4294705152, 2147352576] && places .skrifa == some [2147352576, -262144, 2147352576]

#guard far_sides_of_engines

/-- spec 064 FR4: what an engine reads once of a font for all its glyphs: the advances of `hdmx` at each size, which FreeType leaves for a font whose advances are all the same and for records of another length, and what
`gasp` wants at a size, of which only its version 1 counts. -/
def tables_of_a_size : Bool :=
  open FileTest in
  -- two sizes with the advances of three glyphs; a record is as long as 8 bytes
  let hdmx (size : Int) : List UInt8 := words [0, 2] ++ long size.toNat ++ [20, 9, 5, 6, 7, 0, 0, 0, 30, 9, 8, 9, 10, 0, 0, 0]
  let post (isFixed : Nat) : List UInt8 := words [3, 0, 0, 0, 0, 0] ++ long isFixed ++ (List.replicate 16 0)
  let font (more : List (String × List UInt8)) := (Font.ofFile (fontFile 0x00010000 ([("maxp", words [0, 0x5000, 3])] ++ more))).toOption
  let widths (r : Fonts.Rounding) (more : List (String × List UInt8)) := (font more).map fun f =>
    let own := Widths.of f r
    [20, 30, 25].map fun ppem => (own.at? ppem).map fun all => (List.range 4).map fun k => (all.get k).toOption
  let both := some [some [some 5, some 6, some 7, none], some [some 8, some 9, some 10, none], none]
  let nothing : Option (List (Option (List (Option Nat)))) := some [none, none, none]
  let wishes (version : Int) (most : Nat) := (font [("gasp", words [version, 2, 8, 2, 0xFFFF, 15])]).map fun f => [8, 9, 50].map (Wishes.of f most).at
  let without (most : Nat) := (font []).map fun f => [20, 21].map (Wishes.of f most).at
  widths .skrifa [("hdmx", hdmx 8)] == both && widths .freeType [("hdmx", hdmx 8)] == both && widths .freeType [("hdmx", hdmx 8), ("post", post 0)] == both &&
    widths .freeType [("hdmx", hdmx 8), ("post", post 1)] == nothing && widths .skrifa [("hdmx", hdmx 8), ("post", post 1)] == both && widths .freeType [] == nothing &&
    wishes 1 5 == some [(false, false), (true, true), (true, true)] && wishes 0 5 == some [(false, true), (false, true), (true, true)] &&
    without 5 == some [(false, true), (true, true)] && without 0 == some [(true, false), (true, false)]

#guard tables_of_a_size

/-- spec 064 FR3, FR4: where the top of a glyph is in a font without vertical metrics, which its program puts point 0 at: at the typographic ascender in both engines. FreeType has 16 bits for how far that is from the box of the
glyph, and for the ascender of an instance, to which `MVAR` adds 10 at the end of the axis and 1.25, as a whole number, an eighth of the way there. -/
def tops_of_engines : Bool :=
  open FileTest in
  let program : List UInt8 := [0x00, 0xB1, 0, 5, 0x46, 0x48]
  let glyph (yMax : Int) : List UInt8 := words [1, 0, yMax - 64, 32, yMax, 2, program.length] ++ program ++ [1, 0x11, 1] ++ words [0, 32, -32] ++ words [yMax - 64, 0, 64]
  let font (ascender yMax : Int) : ByteArray :=
    let glyph := glyph yMax ++ [0]
    fontFile 0x00010000 [("MVAR", Rules.Test.mvar ["hasc"]), ("OS/2", Rules.Test.os2 (typo := [ascender, -200, 90, 800, 200])), ("fvar", Rules.Test.fvar), ("glyf", glyph), ("head", headTable 64 100), ("hhea", metricsHeader 1),
      ("hmtx", words [40, 0, 0]), ("loca", words [0, 0, glyph.length / 2]), ("maxp", words [1, 0, 2, 20, 4, 20, 4, 2, 4, 4, 4, 0, 16, 0, 2, 2])]
  let top (numbers : Fonts.Rounding) (ascender yMax place : Int) : Option Int := (do
    let some h ← Fitter.of? (← Font.ofFile (font ascender yMax)) #[place] numbers { ppemX := 64, ppemY := 64 } | throw "no outlines"
    return ((← h.fit 1).1.zone.current[0]!).2 : Read _).toOption
  let of (ascender yMax place : Int) := [top .freeType ascender yMax place, top .skrifa ascender yMax place]
  of 800 64 0 == [some 51200, some 51200] && of 800 64 0x4000 == [some 51840, some 51200] && of 800 64 0x800 == [some 51264, some 51200] &&
    of 32000 (-2000) 0 == [some (-2146304), some 2048000] && of (-32000) 2000 0 == [some 2146304, some (-2048000)] && of 32760 64 0x4000 == [some 2097280, some 2096640]

#guard tops_of_engines

/-- spec 064 FR4: the points of the twilight zone stay from one glyph to the next in FreeType, and begin again in skrifa. -/
theorem twilight_points_of_engines :
    let program : List UInt8 := [0xB0, 0, 0x16, 0xB1, 0, 64, 0x38]
    let last (numbers : Fonts.Rounding) (count : Nat) := (fitted numbers (fontOf [] [] program) { ppemX := 20, ppemY := 20 } count).map (·.2.machine.twilight.current[0]!)
    last .freeType 1 = some (64, 0) ∧ last .freeType 9 = some (576, 0) ∧ last .skrifa 9 = some (0, 0) := by
  decide +kernel

end Fonts.TrueType.Engine.Test
