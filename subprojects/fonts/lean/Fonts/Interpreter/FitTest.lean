import Fonts.FileTest
import Fonts.Interpreter.Fit

/-!
# Tests of glyphs that are fitted to the grid

Fonts of a few glyphs whose programs, sizes, components and metrics say one thing each (`ttch01#using-instructions`, `glyf#composite-glyph-description`, `cvar#`). An em has 64 units, so at 16 pixels for an em a unit is a quarter
of a pixel, 16 of the numbers here.
-/

namespace Fonts.TrueType.FitTest

open Fonts.FileTest

/-- The triangle (0, 0), (32, 0), (0, 64) with a program. -/
def triangle (program : List UInt8 := []) : List UInt8 := words [1, 0, 0, 32, 64, 2, program.length] ++ program ++ [0x31, 0x33, 0x27, 32, 32, 64]

/-- A glyph made of others: each with its flags, its number, and the words behind that. -/
def made (components : List (Int × Int × List Int)) (program : List UInt8 := []) : List UInt8 :=
  let all := components.zipIdx.flatMap fun ((flags, glyph, more), k) =>
    let isLast := k + 1 = components.length
    words ([flags + (if isLast then 0 else 0x20) + if isLast ∧ program ≠ [] then 0x100 else 0, glyph] ++ more)
  words [-1, 0, 0, 32, 64] ++ all ++ if program = [] then [] else words [program.length] ++ program

structure Parts where
  font : List UInt8 := []
  control : List UInt8 := []
  /-- The glyphs from 1 on. Glyph 0 is empty. -/
  glyphs : List (List UInt8) := [triangle]
  values : List Int := [64, 32, 10]
  /-- `flags` of `head`. -/
  flags : Int := 0
  more : List (String × List UInt8) := []

/-- A font: every glyph has an advance of 40 units and a left side of 0, and the same down. Its `maxp` has four functions, sixteen places of the stack and four of the storage, and four points in the twilight zone, or is of version 0.5. -/
def fontOf (p : Parts) (hasProfile : Bool := true) : ByteArray :=
  let glyphs := p.glyphs.map fun g => if g.length % 2 = 0 then g else g ++ [0]
  let places := glyphs.foldl (init := [0, 0]) fun all g => all ++ [all.getLast! + ((g.length / 2 : Nat) : Int)]
  let sides := words [40, 0] ++ words (List.replicate p.glyphs.length 0)
  fontFile 0x00010000 <| ([
    ("cvt ", words p.values), ("fpgm", p.font), ("glyf", glyphs.flatten), ("head", (headTable 64 100).take 16 ++ words [p.flags] ++ (headTable 64 100).drop 18), ("hhea", metricsHeader 1), ("hmtx", sides),
    ("loca", words places), ("maxp", if hasProfile then words [1, 0, p.glyphs.length + 1, 20, 4, 20, 4, 2, 4, 4, 4, 0, 16, 0, 2, 2] else words [0, 0x5000, p.glyphs.length + 1]), ("prep", p.control), ("vhea", metricsHeader 1),
    ("vmtx", sides)] : List (String × List UInt8)) ++ p.more

def at_ (ppemX : Rat) (ppemY : Rat := ppemX) : FitOptions := { ppemX, ppemY }

/-- A glyph after its programs, or why there is none. -/
def fitted (p : Parts) (options : FitOptions := at_ 16) (glyph : Nat := 1) (nesting : Nat := 100) (place : Array Int := #[]) : Except Fault FittedGlyph := do
  let some h ← Hinting.of? (← Font.ofFile (fontOf p)) place options | throw "no outlines"
  return (← h.fit glyph nesting).1

/-- Its points in 1/64 of a pixel, with the four behind them. -/
def places (p : Parts) (options : FitOptions := at_ 16) (glyph : Nat := 1) : Option (List Vector) := (fitted p options glyph).toOption.map (·.zone.current.toList)

/-- What a program of a glyph leaves in the storage, which it writes with the numbers of its places under them. -/
def storage (p : Parts) (options : FitOptions := at_ 16) (glyph : Nat := 1) (place : Array Int := #[]) : Option (List (Option Int)) := (do
  let some h ← Hinting.of? (← Font.ofFile (fontOf p)) place options | throw "no outlines"
  let (_, m) ← h.glyph 100 [] glyph h.machine
  return m.storage.toList : Read _).toOption

/-- The four points behind the outline at 16 pixels for an em: an advance of 40 units across, and down one from a top side of 0, which is at 64 units. -/
def behind : List Vector := [(0, 0), (640, 0), (0, 1024), (0, 384)]

/-! ## Sizes -/

/-- spec 064 FR4: points are scaled by the size across and the size up, to the nearest 64th, halves away from 0 (`ttch01#converting-funits-to-pixels`). With bit 3 of `flags` in `head` a size is a whole number of pixels first. -/
def sizes_of_points : Bool := decide <|
    places {} = some ([(0, 0), (512, 0), (0, 1024)] ++ behind) ∧ places {} (at_ 16 8) = some [(0, 0), (512, 0), (0, 512), (0, 0), (640, 0), (0, 512), (0, 192)] ∧
    places {} (at_ (333 / 64) (1 / 128)) = some [(0, 0), (167, 0), (0, 1), (0, 0), (208, 0), (0, 1), (0, 0)] ∧
    places { flags := 8 } (at_ (31 / 2) (61 / 4)) = some ([(0, 0), (512, 0), (0, 960)] ++ [(0, 0), (640, 0), (0, 960), (0, 360)]) ∧
    places { flags := 7 } (at_ (31 / 2)) = some [(0, 0), (496, 0), (0, 992), (0, 0), (620, 0), (0, 992), (0, 372)] ∧ places {} (at_ 16) 0 = some [(0, 0), (640, 0), (0, 0), (0, -640)]

#guard sizes_of_points

/-- spec 064 FR4: control values are kept for the larger of the two sizes, and read for that of the direction; the font program sees none of them, and the one for control values all (`ttch01#the-control-value-program`). -/
def sizes_of_control_values : Bool := decide <|
    -- the glyph writes the values 0 and 1 along x, and 0 along y, into the places 0, 1 and 2
    let read : List UInt8 := [0x01, 0xB1, 0, 0, 0x45, 0x42, 0xB1, 1, 1, 0x45, 0x42, 0x00, 0xB1, 2, 0, 0x45, 0x42]
    let of (options : FitOptions) := storage { glyphs := [triangle read] } options
    of (at_ 16) = some [some 1024, some 512, some 1024, none] ∧ of (at_ 16 8) = some [some 1024, some 512, some 512, none] ∧ of (at_ 8 16) = some [some 512, some 256, some 1024, none] ∧
    -- the font program writes the value 0, and the one for control values doubles the value 1
    storage { font := [0xB1, 3, 0, 0x45, 0x42], control := [0xB1, 1, 1, 0x45, 0xB0, 128, 0x63, 0x44], glyphs := [triangle read] } = some [some 1024, some 1024, some 1024, some 0]

#guard sizes_of_control_values

/-- `cvar` with one variation: 8 for the value 1 and 100 for a value 9, which the font has not, at the end of its only axis. -/
def oneVariation : List UInt8 := words [1, 0, 1, 14, 7, 0xA000, 0x4000] ++ [2, 1, 1, 8, 1, 8, 100]

/-- `cvar` with a variation of all values, by 2, 3 and 4, in a font with two axes: at the end of the first one, wherever the second is. -/
def allValues : List UInt8 := words [1, 0, 1, 16, 5, 0xA000, 0x4000, 0] ++ [0, 2, 2, 3, 4]

/-- spec 064 FR4: control values vary with the instance, by the share of each region (`cvar#`): 32 and half of 8 units are 36. A region that a place is not in adds nothing, and the default instance has the values of the font. -/
def control_values_of_an_instance : Bool := decide <|
    let of (place : Array Int) (more : List (String × List UInt8)) : Option (List Rat) := (do
      return (← controlValues (← Font.ofFile (fontOf { more })) place).toList : Read _).toOption
    let varying := [("fvar", axes 1), ("cvar", oneVariation)]
    of #[0x2000] varying = some [64, 36, 10] ∧ of #[0x4000] varying = some [64, 40, 10] ∧ of #[0] varying = some [64, 32, 10] ∧ of #[-0x2000] varying = some [64, 32, 10] ∧ of #[0x2000] [("fvar", axes 1)] = some [64, 32, 10] ∧
    -- the smallest step of an axis, and a region without a peak of its own, which the table has to have
    of #[1] varying = some [64, 32 + 1 / 2048, 10] ∧ of #[0x2000] [("fvar", axes 1), ("cvar", words [1, 0, 1, 12, 7, 0x2000] ++ [2, 1, 1, 8, 1, 8, 100])] = none ∧
    -- two axes, of which one has its default
    of #[0x2000, 0] [("fvar", axes 2), ("cvar", allValues)] = some [65, 67 / 2, 12] ∧ of #[0x4000, 0x1000] [("fvar", axes 2), ("cvar", allValues)] = some [66, 35, 14] ∧ of #[0, 0x1000] [("fvar", axes 2), ("cvar", allValues)] = some [64, 32, 10]

#guard control_values_of_an_instance

/-- `gvar` for glyph 1 of two: its point 1 goes 8 units to the right at the end of the only axis, and the point of its advance, the fifth, 16. -/
def oneMoves : List UInt8 :=
  let data := words [1, 10, 8, 0xA000, 0x4000] ++ [2, 1, 1, 3, 1, 8, 16, 0x81]
  words [1, 0, 1, 0, 0, 28, 2, 0, 0, 28, 0, 0, data.length / 2] ++ [0, 0] ++ data

/-- spec 064 FR4: the points of a glyph vary before they are scaled, with those behind them (`gvar#`): half of 8 units are 4, which are 64 here, and all points of a contour go along with the only one that the font names; 40 and half of 16
units are 48. -/
def points_of_an_instance : Bool := decide <|
    let of (place : Array Int) := (fitted { more := [("fvar", axes 1), ("gvar", oneMoves)] } (place := place)).toOption.map (·.zone.current.toList)
    of #[0] = some ([(0, 0), (512, 0), (0, 1024)] ++ behind) ∧ of #[0x2000] = some [(64, 0), (576, 0), (64, 1024), (0, 0), (768, 0), (0, 1024), (0, 384)]

#guard points_of_an_instance

/-- spec 064 FR4: the font program runs without a size: no pixels for an em in either direction, and a size of 0 in points, while the others have both (`ttch01#the-font-program`). A font whose `maxp` has no profile has no
function, no storage and no twilight zone, and its own points still. -/
def programs_without_a_size : Bool := decide <|
    -- MPPEM[] along x and along y and MPS[] into the places 0, 1 and 2
    let write : List UInt8 := [0xB0, 0, 0x4B, 0x42, 0x00, 0xB0, 1, 0x4B, 0x42, 0xB0, 2, 0x4C, 0x42]
    storage { font := write } (at_ 16 8) = some [some 0, some 0, some 0, none] ∧ storage { glyphs := [triangle write] } (at_ 16 8) = some [some 16, some 8, some 512, none] ∧
    (let of (program : List UInt8) : Option (Array Vector) := (do
      let some h ← Hinting.of? (← Font.ofFile (fontOf { control := program } false)) #[] (at_ 16) | throw "no outlines"
      return (← h.fit 1).1.zone.current : Read _).toOption
     -- a function that the program defines, a place that it writes, and a point of the twilight zone that it moves
     of [] = some ([(0, 0), (512, 0), (0, 1024)] ++ behind).toArray ∧ of [0xB0, 0, 0x2C, 0x2D] = none ∧ of [0xB1, 0, 1, 0x42] = none ∧ of [0xB0, 0, 0x16, 0xB1, 0, 1, 0x38] = none)

#guard programs_without_a_size

/-! ## Programs of glyphs -/

/-- spec 064 FR4: a program moves points, and the point of the advance with them: `MDAP[1]` of point 1 at 15 pixels for an em takes 480 to 512, and `SHPIX` moves the second point behind the outline by 30. What it measures as
the original outline is that before it ran. -/
def programs_of_glyphs : Bool := decide <|
    places { glyphs := [triangle [0xB0, 1, 0x2F, 0xB1, 4, 30, 0x38]] } (at_ 15) = some [(0, 0), (512, 0), (0, 960), (0, 0), (630, 0), (0, 960), (0, 360)] ∧
    -- GC[0] and GC[1] of point 1 behind the move
    storage { glyphs := [triangle [0xB0, 1, 0x2F, 0xB1, 0, 1, 0x46, 0x42, 0xB1, 1, 1, 0x47, 0x42]] } (at_ 15) = some [some 512, some 480, none, none] ∧
    -- ROUND[] of 32 for each type of distance: a device that changes none has the same for all
    storage { glyphs := [triangle [0xB1, 0, 32, 0x68, 0x42, 0xB1, 1, 32, 0x69, 0x42, 0xB1, 2, 32, 0x6A, 0x42, 0xB1, 3, 31, 0x6A, 0x42]] } = some [some 64, some 64, some 64, some 0] ∧
    -- with INSTCTRL 1 no program of a glyph runs
    places { control := [0xB1, 1, 1, 0x8E], glyphs := [triangle [0xB0, 1, 0x2F]] } (at_ 15) = some [(0, 0), (480, 0), (0, 960), (0, 0), (600, 0), (0, 960), (0, 360)]

#guard programs_of_glyphs

/-- spec 064 FR4: no point is touched when the program of a glyph begins, in neither direction: both interpolations at once leave all where they are. The points behind the outline belong to it as all others do, and there are four:
`FLIPPT` finds the last one, and nothing behind that. -/
def points_at_the_beginning : Bool := decide <|
    -- IUP[x] and IUP[y] behind a move of point 1 across by 16: point 0 stays and point 2, which stands over point 0, too; and point 1 would go back if it were not touched
    places { glyphs := [triangle [0xB1, 1, 16, 0x38, 0x31, 0x30]] } = some ([(16, 0), (528, 0), (16, 1024)] ++ behind) ∧ places { glyphs := [triangle [0x31, 0x30]] } = some ([(0, 0), (512, 0), (0, 1024)] ++ behind) ∧
    (fitted { glyphs := [triangle [0xB0, 6, 0x80]] }).toOption.map (·.zone.isOn.toList) = some [true, true, true, true, true, true, false] ∧ places { glyphs := [triangle [0xB0, 7, 0x80]] } = none ∧
    (fitted {}).toOption.map (·.zone.touched.toList) = some (List.replicate 7 (false, false))

#guard points_at_the_beginning

/-- spec 064 FR4: with ClearType an old font moves a point by a small step up or down only if it was touched before, and in a glyph that is made of others always (`cleartype#deltap-and-shpix`): so a program sees which of both it is in. -/
def kinds_of_glyphs : Bool := decide <|
    let options : FitOptions := { at_ 16 with rendering := { isClearType := true } }
    -- SVTCA[y] and SHPIX of point 1 by 16
    let program : List UInt8 := [0x00, 0xB1, 1, 16, 0x38]
    let of (glyphs : List (List UInt8)) (glyph : Nat) := (fitted { glyphs } options glyph).toOption.map fun g => g.zone.current[1]!
    of [triangle program] 1 = some (512, 0) ∧ of [triangle, made [(3, 1, [0, 0])] program] 2 = some (512, 16)

#guard kinds_of_glyphs

/-- spec 064 FR4, FR10: a glyph takes work: 1 for itself, 1 for each of its points and for each byte of its variations, 1 for each point that is put into another one, and what its instructions go over (Annex G). -/
def work_of_glyphs : Bool := decide <|
    let isDone (p : Parts) (glyph work : Nat) (place : Array Int := #[]) : Bool := (fitted p { at_ 16 with work } glyph (place := place)).isOk
    -- the triangle takes 4, and with PUSHB and POP 2 and 1 more; one that is made of it 5, and 3 to put it there
    [4, 3].map (isDone {} 1) = [true, false] ∧ [7, 6].map (isDone { glyphs := [triangle [0xB0, 0, 0x21]] } 1) = [true, false] ∧ [8, 7].map (isDone { glyphs := [triangle, made [(3, 1, [0, 0])]] } 2) = [true, false] ∧
    [1, 0].map (isDone {} 0) = [true, false] ∧
    -- its variations have 18 bytes, a region of one axis for seven points, and two deltas in each direction
    [34, 33].map (isDone { more := [("fvar", axes 1), ("gvar", oneMoves)] } 1 · #[0x2000]) = [true, false]

#guard work_of_glyphs

/-- spec 064 FR4: from the points to an outline in pixels from the left point behind it on, with the advances across and down, and another width in the place of that (`tt_instructing_glyphs#phantom-points`). -/
def outlines_of_fitted_glyphs : Bool := decide <|
    -- SHPIX moves the left point by 32/64, the right one by 96/64, and along y the upper one by 16/64 and the lower one by -16/64
    let move : List UInt8 := [0xB1, 3, 32, 0x38, 0xB1, 4, 96, 0x38, 0x00, 0xB1, 5, 16, 0x38, 0xB8, 0, 6, 0xB8, 0xFF, 0xF0, 0x38]
    let g := (fitted { glyphs := [triangle move] }).toOption
    g.map (·.outline) = some { points := #[⟨-1 / 2, 0, .on⟩, ⟨15 / 2, 0, .on⟩, ⟨-1 / 2, 16, .on⟩], ends := #[2] } ∧ g.map (·.advances) = some (11, 21 / 2) ∧
    g.map (fun g => (g.withWidth 100).zone.current.toList) = some [(0, 0), (512, 0), (0, 1024), (32, 0), (132, 0), (0, 1040), (0, 368)] ∧ g.map (·.size) = some 3 ∧
    -- FLIPPT of point 1
    (fitted { glyphs := [triangle [0xB0, 1, 0x80]] }).toOption.map (·.outline.points.toList.map (·.kind)) = some [.on, .quadratic, .on]

#guard outlines_of_fitted_glyphs

/-! ## Glyphs made of others -/

/-- The points of the triangle where a glyph has it as its only component, and the last points of the contours. -/
def placed (components : List (Int × Int × List Int)) : Option (List Vector × List Nat) :=
  (fitted { glyphs := [triangle, made components] } (glyph := 2)).toOption.map fun g => (g.points.toList, g.zone.ends.toList)

/-- spec 064 FR4: a component goes to its place in the glyph, and that to whole pixels with ROUND_XY_TO_GRID, halves away from 0. Its points come behind those before it, its contours too. -/
def places_of_components : Bool := decide <|
    placed [(3, 1, [10, -6])] = some ([(160, -96), (672, -96), (160, 928)], [2]) ∧ placed [(7, 1, [10, -6])] = some ([(192, -128), (704, -128), (192, 896)], [2]) ∧
    placed [(7, 1, [9, -5])] = some ([(128, -64), (640, -64), (128, 960)], [2]) ∧
    placed [(3, 1, [0, 0]), (3, 1, [10, 2])] = some ([(0, 0), (512, 0), (0, 1024), (160, 32), (672, 32), (160, 1056)], [2, 5])

#guard places_of_components

/-- spec 064 FR4: the whole pixels of ROUND_XY_TO_GRID far from 0: 62 and 66 units are 992 and 1056, which go to 1024 and 1088, and 65 are 1040, which go to 1024. -/
def far_places_of_components : Bool := decide <|
    placed [(7, 1, [62, 66])] = some ([(1024, 1088), (1536, 1088), (1024, 2112)], [2]) ∧ placed [(7, 1, [65, 65])] = some ([(1024, 1024), (1536, 1024), (1024, 2048)], [2])

#guard far_places_of_components

/-- spec 064 FR4: points of components keep what they are, on the curve or beside it, in the order of the components, and the four behind them come last and are on it. -/
def kinds_of_points_of_components : Bool := decide <|
    -- FLIPPT of point 1 in the first part and of point 0 in the second, and of the left point behind the outline in both, which the glyph does not have
    let glyphs := [triangle [0xB0, 1, 0x80, 0xB0, 3, 0x80], triangle [0xB0, 0, 0x80], made [(3, 1, [0, 0]), (3, 2, [0, 0])]]
    (fitted { glyphs } (glyph := 3)).toOption.map (·.zone.isOn.toList) = some [true, false, true, false, true, true, true, true, true, true]

#guard kinds_of_points_of_components

/-- spec 064 FR4: a component goes through its matrix, each number of it to the nearest 64th; and its offset with SCALED_COMPONENT_OFFSET, unless the other flag is there as well. -/
def matrices_of_components : Bool := decide <|
    let of (flags : Int) (more : List Int) := (fitted { glyphs := [triangle, made [(flags, 1, more)]] } (glyph := 2)).toOption.map fun g => g.zone.current.toList.take g.size
    -- a half; 1/2 across and 1/4 up; x' = y / 4, y' = x / 2; and the first once more with an offset that is scaled, and with both flags
    of 0x0B [10, 2, 0x2000] = some [(160, 32), (416, 32), (160, 544)] ∧ of 0x43 [0, 0, 0x2000, 0x1000] = some [(0, 0), (256, 0), (0, 256)] ∧ of 0x83 [0, 0, 0, 0x2000, 0x1000, 0] = some [(0, 0), (0, 256), (256, 0)] ∧
    of 0x80B [10, 2, 0x2000] = some [(80, 16), (336, 16), (80, 528)] ∧ of 0x180B [10, 2, 0x2000] = of 0x0B [10, 2, 0x2000] ∧ of 0x883 [10, 2, 0, 0x2000, 0x1000, 0] = some [(8, 80), (8, 336), (264, 80)] ∧
    -- 0x0021 / 0x4000 of 512 is 1.03, and of 1024 it is 2.06
    of 0x0B [0, 0, 0x21] = some [(0, 0), (1, 0), (0, 2)] ∧ of 0x0B [0, 0, 0x28] = some [(0, 0), (1, 0), (0, 3)]

#guard matrices_of_components

/-- spec 064 FR4: a component is put so that one of its points is where one of the glyph is, which can be one behind the outline of either; the point goes through the matrix first. -/
def components_at_points : Bool := decide <|
    let of (components : List (Int × Int × List Int)) := (fitted { glyphs := [triangle, made components] } (glyph := 2)).toOption.map fun g => (g.zone.current.toList.take g.size).drop 3
    -- point 2 of the second one at point 1 of the first; its point of the advance, the fifth, at the same; and its point 0 at the one of the glyph's own advance, which is the fifth of the points so far
    of [(3, 1, [0, 0]), (1, 1, [1, 2])] = some [(512, -1024), (1024, -1024), (512, 0)] ∧ of [(3, 1, [0, 0]), (1, 1, [1, 4])] = some [(-128, 0), (384, 0), (-128, 1024)] ∧
    of [(3, 1, [0, 0]), (1, 1, [4, 0])] = some [(640, 0), (1152, 0), (640, 1024)] ∧ of [(3, 1, [0, 0]), (9, 1, [1, 2, 0x2000])] = some [(512, -512), (768, -512), (512, 0)] ∧
    of [(3, 1, [0, 0]), (1, 1, [7, 0])] = none ∧ of [(3, 1, [0, 0]), (1, 1, [0, 7])] = none

#guard components_at_points

/-- spec 064 FR4: each component is fitted by itself first, and then the program of the glyph runs over all points, whose original places are those before it; its own instructions see a glyph that is made of others
(`ttch01#glyph-programs-and-persistence`). With USE_MY_METRICS the glyph has the metrics of the component after its program. -/
def programs_of_components : Bool := decide <|
    -- at 15 pixels the component puts its point 1 at 512 and its advance from 600 to 640
    let part := triangle [0xB0, 1, 0x2F, 0xB1, 4, 40, 0x38]
    let of (flags : Int) (program : List UInt8) : Option (List Vector) := places { glyphs := [part, made [(flags, 1, [0, 0])] program] } (at_ 15) 2
    of 3 [] = some [(0, 0), (512, 0), (0, 960), (0, 0), (600, 0), (0, 960), (0, 360)] ∧ of 0x203 [] = some [(0, 0), (512, 0), (0, 960), (0, 0), (640, 0), (0, 960), (0, 360)] ∧
    -- the glyph moves point 1 by 10 more, and the point of its advance by 5
    of 0x203 [0xB1, 1, 10, 0x38, 0xB1, 4, 5, 0x38] = some [(0, 0), (522, 0), (0, 960), (0, 0), (645, 0), (0, 960), (0, 360)] ∧
    -- GC[1] in the glyph has what the component left
    storage { glyphs := [part, made [(3, 1, [0, 0])] [0xB1, 0, 1, 0x47, 0x42]] } (at_ 15) 2 = some [some 512, none, none, none] ∧
    -- what a component writes is there for the glyph: the component writes 7 into place 3, and the glyph that into place 2
    storage { glyphs := [triangle [0xB1, 3, 7, 0x42], made [(3, 1, [0, 0])] [0xB1, 2, 3, 0x43, 0x42]] } (at_ 16) 2 = some [none, none, some 7, some 7]

#guard programs_of_components

/-- spec 064 FR4, FR10: components can be made of others, as deep as is asked for, and never of themselves; a glyph that is not there is a fault, and so is one of its parts. -/
def components_of_components : Bool := decide <|
    let glyphs := [triangle, made [(3, 1, [4, 0])], made [(3, 2, [0, 4])]]
    let why (p : Parts) (glyph : Nat) (nesting : Nat := 100) : Option Fault := match fitted p (at_ 16) glyph nesting with | .ok _ => none | .error fault => some fault
    (fitted { glyphs } (glyph := 3)).toOption.map (·.zone.current.toList.take 3) = some [(64, 64), (576, 64), (64, 1088)] ∧
    why { glyphs } 3 3 = none ∧ why { glyphs } 3 2 = some (.limit "composite glyphs inside of each other") ∧ why { glyphs := [made [(3, 1, [0, 0])]] } 1 = some (.broken "a composite glyph inside of itself") ∧
    (why { glyphs := [made [(3, 9, [0, 0])]] } 1).isSome = true ∧ (why { glyphs } 9).isSome = true ∧
    -- an empty component adds nothing
    (fitted { glyphs := [triangle, made [(3, 0, [0, 0]), (3, 1, [0, 0])]] } (glyph := 2)).toOption.map (·.size) = some 3

#guard components_of_components

/-! ## ClearType and pixels -/

/-- spec 064 FR4: with ClearType and compatible widths a glyph has the advance that it has in black and white, where its program runs without ClearType, and with either way to draw it keeps its outline; at another size both are
made anew (`cleartype#compatible-width-cleartype-selector-bit-7-return-bit-14`). -/
def widths_of_two_fonts : Bool := decide <|
    -- where GETINFO says that there is no ClearType the point of the advance goes 70 to the right; the font knows ClearType
    let program : List UInt8 := [0xB0, 64, 0x88, 0x5C, 0x58, 0xB1, 4, 70, 0x38, 0x59, 0xB1, 1, 6, 0x38]
    let font := fontOf { control := [0xB1, 4, 3, 0x8E], glyphs := [triangle program] }
    let of (sizes : List Rat) (rendering : Rendering) : Option (List Vector) := (do
      let all := sizes.map fun size => ({ at_ size with rendering } : FitOptions)
      let some h ← Fitter.of? (← Font.ofFile font) #[] (all.headD (at_ 16)) | throw "no outlines"
      let h ← all.tail.foldlM (init := h) fun h options => h.atSize options
      return (← (← h.fit 1).2.fit 1).1.zone.current.toList.take 5 : Read _).toOption
    let clear : Rendering := { isClearType := true }
    of [16] {} = some [(0, 0), (518, 0), (0, 1024), (0, 0), (710, 0)] ∧ of [16] clear = some [(0, 0), (518, 0), (0, 1024), (0, 0), (640, 0)] ∧
    of [16] { clear with hasCompatibleWidths := true } = some [(0, 0), (518, 0), (0, 1024), (0, 0), (710, 0)] ∧ of [16, 15] { clear with hasCompatibleWidths := true } = some [(0, 0), (486, 0), (0, 960), (0, 0), (670, 0)] ∧
    of [16, 15] clear = some [(0, 0), (486, 0), (0, 960), (0, 0), (576, 0)] ∧ of [33 / 2] { clear with isSubpixelPositioned := true } = some [(0, 0), (534, 0), (0, 1056), (0, 0), (660, 0)] ∧
    of [653 / 40] { clear with isSubpixelPositioned := true } = some [(0, 0), (528, 0), (0, 1045), (0, 0), (652, 0)]

#guard widths_of_two_fonts

/-- spec 064 FR4: the pixels of a glyph: its outline from the left point behind it on, with the dropouts that its program asks for (`ttch01#from-font-file-to-paper`). -/
def pixels_of_glyphs : Bool :=
  let of (program : List UInt8) (options : FitOptions) (left bottom : Int) (width height : Nat) : Option (List String) :=
    (fitted { glyphs := [triangle program] } options >>= fun g => g.bitmap options left bottom width height).toOption.map fun rows => rows.toList.reverse.map fun row => String.ofList (row.toList.map fun isOn => if isOn then '#' else '.')
  let (none_, left, right) := (some (List.replicate 4 ".."), some (List.replicate 4 "#."), some (List.replicate 4 ".#"))
  of [] (at_ 4) 0 0 3 5 = some ["...", "...", "#..", "#..", "##."] &&
    -- the left point moved by a pixel to the left: all goes one to the right
    of [0xB0, 3, 0xB8, 0xFF, 0xC0, 0x38] (at_ 4) 0 0 4 5 = some ["....", "....", ".#..", ".#..", ".##."] &&
    -- at a pixel for an em across the glyph is half a pixel wide, between the centers of the columns -1 and 0: SCANCTRL for all sizes, with SCANTYPE 0, 4 and 2
    of [0xB8, 1, 0xFF, 0x85] (at_ 1 4) (-1) 0 2 4 = left && of [0xB8, 1, 0xFF, 0x85, 0xB0, 4, 0x8D] (at_ 1 4) (-1) 0 2 4 = right && of [0xB8, 1, 0xFF, 0x85, 0xB0, 2, 0x8D] (at_ 1 4) (-1) 0 2 4 = none_ &&
    -- a word that asks for glyphs that are stretched, and for those that are turned; and one for 3 pixels at most, which the height is not
    of [0xB8, 4, 0x10, 0x85] (at_ 1 4) (-1) 0 2 4 = left && of [0xB8, 2, 0x10, 0x85] (at_ 1 4) (-1) 0 2 4 = none_ && of [0xB8, 2, 0x10, 0x85] { at_ 1 4 with isRotated := true } (-1) 0 2 4 = left &&
    of [0xB8, 1, 3, 0x85] (at_ 1 4) (-1) 0 2 4 = none_ && of [0xB8, 1, 4, 0x85] (at_ 1 4) (-1) 0 2 4 = left && of [0xB8, 4, 0x10, 0x85] (at_ 1) (-1) 0 2 1 = some [".."]

#guard pixels_of_glyphs

end Fonts.TrueType.FitTest
