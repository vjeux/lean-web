import Fonts.Interpreter.Run
import Fonts.Interpreter.Scan
import Fonts.Glyph

/-!
# Glyphs fitted to the grid

How the programs of a font work together (`ttch01#using-instructions`, `ttch01#the-font-program`, `ttch01#the-control-value-program`,
`ttch01#glyph-programs-and-persistence`): the font program runs once, the one for control values for each size, and the one of a glyph for each glyph, over
the outline that was scaled to pixels. A component is fitted by itself before the glyph that it is in.
-/

namespace Fonts.TrueType

open Raster

/-! ## Before glyphs -/

/-- The control values of a font at an instance (`cvar#`, `ttch01#the-control-value-program`): the numbers of `cvt ` with the deltas of `cvar`, which has one
for each value that a region names, in the way of `gvar`. Each region of `cvar` has its own peak, for the table has no list of them. A delta for a value that is not there does nothing.
[`cvar#table-format/21,24-26`, `otvarcommonformats#differences-between-gvar-and-cvar-tables/11,16,19`, `otvarcommonformats#packed-point-numbers/4,8,10`,
`otvarcommonformats#tuple-variation-store-header/7`, `otvaroverview#variation-data-tables-and-miscellaneous-requirements/23`, `ttch01#the-control-value-program/4,11`] -/
def controlValues (f : Font) (instance_ : Array Int) (rounding : Rounding := .exact) : Read (Array Rat) := do
  let some b ← f.table? (.of "cvt ") | return #[]
  let own ← (Array.range (b.size / 2)).mapM fun k => b.i16 (2 * k)
  let mut all : Array Rat := own.map fun (x : Int) => (x : Rat)
  if instance_.all (· = 0) then return all
  let some v ← f.table? (.of "cvar") | return all
  let axisCount ← f.axisCount
  let t ← Cvar.read axisCount v
  let shared ← SharedTuples.read axisCount 0 v
  for v in ← readTupleVariations v t.tupleVariationCount t.dataOffset.offset t.tupleVariationHeaders shared.sharedTuples do
    let scalar ← rounding.readScalar (← v.region).toList instance_.toList mostBits
    if scalar = 0 then continue
    let (points?, deltas) ← v.deltas all.size 1
    for p in points?.getD (Array.range all.size), d in deltas[0]! do all := all.modify p (· + scalar * d)
  return all

/-- What a font gives to its programs, and the machine after the font program, or after that and the one for control values. -/
structure Hinting where
  source : Source
  env : Env
  machine : Machine
  /-- The control values of the font, in its units, and the program that sets them for a size. -/
  values : Array Rat
  program : Bytes
  /-- Whether an em has a whole number of pixels: bit 3 of `flags` in `head`. -/
  isWhole : Bool
  /-- How many points there are in the twilight zone. -/
  numTwilight : Nat
  /-- Work for one glyph with all of its parts. -/
  work : Nat
deriving Inhabited

/-- How large glyphs are, and how they are drawn.
[`ttch01#converting-funits-to-pixels/4`, `ttch01#display-device-characteristics/3`] -/
structure FitOptions where
  ppemX : Rat
  ppemY : Rat
  /-- The size in points, or that of 72 pixels for an inch. -/
  pointSize? : Option Rat := none
  isRotated : Bool := false
  rendering : Rendering := {}
  compensation : Int := 0
  /-- How much work one glyph can be, and each of the two other programs: numbers that are read and computed, instructions, and the points and elements of the stack that these go over (spec 064, Annex G). -/
  work : Nat := mostWork

def outcome {α : Type} (r : EStateM.Result Fault Machine α) : Read (α × Machine) := match r with
  | .ok a m => .ok (a, m)
  | .error fault _ => .error fault

/-- A font after its own program, which runs once, "the first time a font is accessed" (`ttch01#the-font-program`): there is no size yet, so an em has no pixels and
every control value is 0. `maxp` says how much storage there is, how many functions and how many points in the twilight zone; a version of it without
these has none of them. A program that cannot go on is a fault, whatever an engine draws then.
[`fpgm#/1,5`, `tt_instructing_glyphs#zones/6`, `tt_instructions#read-store/4`, `tt_instructions#write-store/5`, `ttch01#the-font-program/1`, `ttch01#the-storage-area/7`] -/
def Hinting.start? (f : Font) (instance_ : Array Int) (rendering : Rendering := {}) (work : Nat := mostWork) : Read (Option Hinting) := do
  let .trueType source ← f.outlines instance_ | return none
  let (_, profile?) ← f.maxp
  let of (field : MaxpTrueType → Nat) : Nat := (profile?.map field).getD 0
  let head ← f.head
  let env : Env := { program := .font, ppemX := 0, ppemY := 0, pointSize := 0, unitsPerEm := head.unitsPerEm, rendering, axes := instance_, numFunctions := of (·.maxFunctionDefs) }
  let program (name : String) : Read Bytes := return (← f.table? (.of name)).getD default
  let values ← controlValues f instance_
  let numTwilight := of (·.maxTwilightPoints)
  let (_, machine) ← outcome ((runProgram (← program "fpgm") env).run (.new (of (·.maxStorage)) (values.map fun _ => 0) numTwilight work))
  return some { source, env, machine, values, program := ← program "prep", isWhole := head.flags.testBit 3, numTwilight, work }

/-- A font at a size (`ttch01#converting-funits-to-pixels`, `ttch01#display-device-characteristics`): the program for control values, over these in pixels, with the
twilight zone and the graphics state as they are at the beginning (`ttch01#the-control-value-program`). It can come behind one for another size: functions and
instructions that this run defines no more are those of the run before (`ttch01#the-control-value-program`), and the storage keeps what it had, as it
"may" (`ttch01#glyph-programs-and-persistence`).
[`prep#/4`, `tt_graphics_state#/5`, `tt_instructions#managing-the-control-value-table/4`, `ttch01#the-control-value-program/1,12,16,20,21`, `ttch01#the-graphics-state/7`,
`ttch01#the-storage-area/3`] -/
def Hinting.atSize (h : Hinting) (options : FitOptions) : Read Hinting := do
  let size (x : Rat) : Rat := if h.isWhole then nearestOf x else x
  let (ppemX, ppemY) := (size options.ppemX, size options.ppemY)
  let env : Env := { h.env with
    program := .controlValue, ppemX, ppemY, pointSize := options.pointSize?.getD options.ppemY, isRotated := options.isRotated, rendering := options.rendering, compensation := options.compensation }
  let most := max ppemX ppemY
  let controlValues := h.values.map fun x => nearestOf (x * most * 64 / env.unitsPerEm)
  let (_, machine) ← outcome ((runProgram h.program env).run { h.machine with controlValues, graphics := {}, work := options.work, twilight := .twilight h.numTwilight })
  return { h with env, machine, work := options.work }

/-- A font at its first size. -/
def Hinting.of? (f : Font) (instance_ : Array Int) (options : FitOptions) : Read (Option Hinting) := do
  let some h ← Hinting.start? f instance_ options.rendering options.work | return none
  some <$> h.atSize options

/-! ## Glyphs -/

/-- A glyph in 1/64 of a pixel, with its four phantom points at the end. -/
structure FittedGlyph where
  zone : Zone
  /-- The words of `SCANCTRL` and `SCANTYPE` after its program. -/
  scanControl : Nat
  scanType : Nat
deriving Inhabited

/-- How many points of a zone belong to its outline. -/
def FittedGlyph.size (g : FittedGlyph) : Nat := g.zone.current.size - 4

/-- The points of its outline, and the four behind them (`tt_instructing_glyphs#phantom-points`): on the left and on the right, above and below. -/
def FittedGlyph.points (g : FittedGlyph) : Array Vector := g.zone.current.extract 0 g.size
def FittedGlyph.phantoms (g : FittedGlyph) : Array Vector := g.zone.current.extract g.size

/-- The program of a glyph over its points (`ttch01#the-graphics-state`): the graphics state begins again, also for a glyph without a program, the original outline
is that before the program, and nothing is touched. The storage and the control values go on to the glyph that this one is a part of
(`ttch01#glyph-programs-and-persistence/9,10`). `points` has the phantom points, and `isOn` is about the outline alone.
[`tt_instructions#instruction-execution-control/12,31`, `ttch01#from-font-file-to-paper/4,12`, `ttch01#glyph-programs-and-persistence/8`, `ttch01#what-are-instructions/10`] -/
def Hinting.instruct (h : Hinting) (m : Machine) (code : Bytes) (isComposite : Bool) (points : Array Vector) (isOn : Array Bool) (ends : Array Nat) : Read (FittedGlyph × Machine) := do
  let zone : Zone := { original := points, current := points, touched := .replicate points.size (false, false), isOn := isOn ++ .replicate 4 true, ends }
  let graphics := h.machine.graphics.forGlyph
  let m := { m with glyph := zone, graphics }
  let m ← if graphics.inhibitsGlyphs then pure m else (·.2) <$> outcome ((runProgram code { h.env with program := .glyph isComposite }).run m)
  return ({ zone := m.glyph, scanControl := m.graphics.scanControl, scanType := m.graphics.scanType }, m)

/-- The points of a glyph in pixels.
[`ttch01#converting-funits-to-pixels/1,3`, `ttch01#device-space/3,5`, `ttch01#display-device-characteristics/20,21`, `ttch01#from-font-file-to-paper/2,3,9`, `ttch01#funits-and-the-grid/11`] -/
def Hinting.scale (h : Hinting) (points : Array (Rat × Rat)) : Array Vector :=
  points.map fun (x, y) => (nearestOf (x * h.env.ppemX * 64 / h.env.unitsPerEm), nearestOf (y * h.env.ppemY * 64 / h.env.unitsPerEm))

/-- A glyph, fitted (`glyf#composite-glyph-description`): a simple one is scaled and its program runs, and so does one without a description, as one without points. Of a composite one each component is fitted by itself,
turned and put to its place, which goes to whole pixels with ROUND_XY_TO_GRID; then its own program runs over all points. Each glyph and each of its points is some work, as are the numbers of its variations.
[`glyf#composite-glyph-description/25-29,42`, `glyf/Component Glyph flags/3,4`, `prep#/5`, `ttch01#from-font-file-to-paper/5`] -/
def Hinting.glyph (h : Hinting) : (nesting : Nat) → (parents : List Nat) → (glyph : Nat) → Machine → Read (FittedGlyph × Machine)
  | 0, _, _, _ => .error (.limit "composite glyphs inside of each other")
  | nesting + 1, parents, glyph, m => do
    if parents.contains glyph then throw "a composite glyph inside of itself"
    let work ← spend m.work 1
    let s := h.source
    let (left, top, shape) := match ← s.glyphs.get glyph with
      | some ⟨header, shape, _⟩ => (header.xMin, header.yMax, shape)
      | none => (0, 0, .simple default)
    let own ← s.phantoms glyph left top
    match shape with
    | .simple g =>
      let (points, work) ← s.vary glyph g.endPtsOfContours (g.points.map (fun p => (p.x, p.y)) ++ own) (← spend work g.points.size)
      h.instruct { m with work } g.instructions false (h.scale points) (g.points.map (·.onCurve)) g.endPtsOfContours
    | .composite g =>
      let (moved, work) ← s.vary glyph #[] (g.offsets ++ own) work
      let mut (m, phantoms) := ({ m with work }, h.scale (moved.extract g.components.size))
      let mut (points, isOn, ends) : Array Vector × Array Bool × Array Nat := (#[], #[], #[])
      for c in g.components, offset in moved do
        let (part, after) ← h.glyph nesting (glyph :: parents) c.glyph m
        m := { after with work := ← spend after.work part.size }
        let turned := part.points.map fun v => let (x, y) := Source.turn c (v.1, v.2); (nearestOf x, nearestOf y)
        let offset : Vector ← match c.placement with
          | .points inParent inChild => match (points ++ phantoms)[inParent]?, (turned ++ part.phantoms)[inChild]? with
            | some p, some q => pure (minus p q)
            | _, _ => throw "a component is placed by a point that is not there"
          | .offset x y =>
            let v := (h.scale #[Source.offsetOf c .exact (x, y) offset])[0]!
            pure (if c.roundXYToGrid then (nearest v.1 64 * 64, nearest v.2 64 * 64) else v)
        ends := ends ++ part.zone.ends.map (· + points.size)
        points := points ++ turned.map fun v => (v.1 + offset.1, v.2 + offset.2)
        isOn := isOn ++ part.zone.isOn.extract 0 part.size
        -- the metrics of a component are its phantom points after its program
        if c.useMyMetrics then phantoms := part.phantoms
      h.instruct m g.instructions true (points ++ phantoms) isOn ends

/-- A glyph, and the font for the next one. Each glyph has its own work, and begins with the storage and the control values of the control value program, whatever
the one before did with them, as an implementation "may" have it; the points of the twilight zone stay as that one left them until there is another size
(`ttch01#glyph-programs-and-persistence/7`).
[`ttch01#glyph-programs-and-persistence/2,3,6`, `ttch01#the-storage-area/4`] -/
def Hinting.fit (h : Hinting) (glyph : Nat) (nesting : Nat := mostNesting) : Read (FittedGlyph × Hinting) := do
  let (g, m) ← h.glyph nesting [] glyph { h.machine with work := h.work }
  return (g, { h with machine := { h.machine with twilight := m.twilight } })

/-- The outline of a fitted glyph in pixels, from its left phantom point on (`tt_instructing_glyphs#phantom-points`). -/
def FittedGlyph.outline (g : FittedGlyph) : Outline Rat :=
  let origin := g.phantoms[0]!.1
  { points := g.points.zipWith (fun (x, y) isOn => { x := mkRat (x - origin) 64, y := mkRat y 64, kind := if isOn then .on else .quadratic }) g.zone.isOn
    ends := g.zone.ends }

/-- Its advances in pixels, across and down: from the first phantom point to the second, and from the third to the fourth. These are the widths of the
device.
[`tt_instructing_glyphs#phantom-points/6-8`] -/
def FittedGlyph.advances (g : FittedGlyph) : Rat × Rat := (mkRat (g.phantoms[1]!.1 - g.phantoms[0]!.1) 64, mkRat (g.phantoms[2]!.2 - g.phantoms[3]!.2) 64)

/-- A glyph whose advance width is another one, in 1/64 of a pixel. -/
def FittedGlyph.withWidth (g : FittedGlyph) (width : Int) : FittedGlyph :=
  { g with zone := { g.zone with current := g.zone.current.modify (g.size + 1) fun v => (g.phantoms[0]!.1 + width, v.2) } }

/-! ## Advances with ClearType -/

/-- A font at a size with what draws its glyphs. With ClearType and compatible widths there is a second one, for black and white alone, whose advances count
(`cleartype#compatible-width-cleartype-selector-bit-7-return-bit-14`). -/
structure Fitter where
  own : Hinting
  bilevel? : Option Hinting := none
deriving Inhabited

private def twoLevels (options : FitOptions) : FitOptions := { options with rendering := { version := options.rendering.version } }

private def isCompatible (options : FitOptions) : Bool := options.rendering.isClearType && options.rendering.hasCompatibleWidths

def Fitter.of? (f : Font) (instance_ : Array Int) (options : FitOptions) : Read (Option Fitter) := do
  let some own ← Hinting.of? f instance_ options | return none
  let bilevel? ← if isCompatible options then Hinting.of? f instance_ (twoLevels options) else pure none
  return some { own, bilevel? }

/-- The same font at another size, or with other ways to draw. -/
def Fitter.atSize (h : Fitter) (options : FitOptions) : Read Fitter := do
  let own ← h.own.atSize options
  let bilevel? ← if isCompatible options then some <$> (h.bilevel?.getD h.own).atSize (twoLevels options) else pure none
  return { own, bilevel? }

/-- A glyph and the font for the next one. With ClearType a glyph is "adjusted post hinting" to the advance width that it has in black and white, or its width goes
to a sixteenth of a pixel where glyphs stand between pixels, and to a whole one otherwise
(`cleartype#compatible-width-cleartype-selector-bit-7-return-bit-14`). Nothing says what else an adjusted glyph changes, so its outline stays
(`docs/open-points.md`).
[`cleartype#compatible-width-cleartype-selector-bit-7-return-bit-14/2,3`] -/
def Fitter.fit (h : Fitter) (glyph : Nat) : Read (FittedGlyph × Fitter) := do
  let (g, own) ← h.own.fit glyph
  let widthOf (g : FittedGlyph) : Int := (g.advances.1 * 64).num
  let r := h.own.env.rendering
  if !r.isClearType then return (g, { h with own })
  match h.bilevel? with
  | some two =>
    let (black, two) ← two.fit glyph
    return (g.withWidth (widthOf black), { own, bilevel? := some two })
  | none =>
    let step : Nat := if r.isSubpixelText then 4 else 64
    return (g.withWidth (nearest (widthOf g) step * step), { h with own })

end Fonts.TrueType

namespace Fonts

open TrueType

/-- The pixels of a glyph (`ttch01#from-font-file-to-paper`): it is scaled, its instructions run, and the scan converter turns pixels on by the rules that the program
of the glyph has chosen. `left` and `bottom` are the first column and row.
[`ttch01#from-font-file-to-paper/6,15`, `ttch01#the-scan-converter/1`] -/
def TrueType.FittedGlyph.bitmap (g : FittedGlyph) (options : FitOptions) (left bottom : Int) (width height : Nat) : Read (Array (Array Bool)) := do
  let isOn := Scan.isDropoutOn g.scanControl options.ppemY options.isRotated (options.ppemX ≠ options.ppemY)
  -- a path has y down, and the rules of the scan converter speak of the bottom
  let up ← g.outline.pathBy { Outline.exact with place := fun x y => ⟨x, y⟩ }
  return Scan.convert up (if isOn then Scan.dropout? g.scanType else none) left bottom width height

end Fonts
