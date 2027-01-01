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
for each value that a region names, in the way of `gvar`. -/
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
    let points := points?.getD (Array.range all.size)
    for p in points, d in deltas[0]! do
      if p < all.size then all := all.set! p (all[p]! + scalar * d)
  return all

/-- What a font gives to its programs, and the machine after the font program, or after that and the one for control values. -/
structure Hinting where
  source : Source
  env : Env := {}
  machine : Machine := {}
  /-- The control values of the font, in its units, and the program that sets them for a size. -/
  values : Array Rat := #[]
  program : Bytes := default
  /-- Whether an em has a whole number of pixels: bit 3 of `flags` in `head`. -/
  isWhole : Bool := false
  /-- How many points there are in the twilight zone. -/
  numTwilight : Nat := 0
  /-- Work for the program of one glyph. -/
  work : Nat := 1000000
deriving Inhabited

/-- How large glyphs are, and how they are drawn. -/
structure FitOptions where
  ppemX : Rat
  ppemY : Rat
  /-- The size in points, or that of 72 pixels for an inch. -/
  pointSize? : Option Rat := none
  isRotated : Bool := false
  rendering : Rendering := {}
  compensation : Int := 0
  work : Nat := 1000000

def outcome {α : Type} (r : EStateM.Result Fault Machine α) : Read (α × Machine) := match r with
  | .ok a m => .ok (a, m)
  | .error fault _ => .error fault

/-- A font after its own program, which runs once, "the first time a font is accessed" (`ttch01#the-font-program`): there is no size yet, so an em has no pixels and
every control value is 0. `maxp` says how much storage there is, how many functions and how many points in the twilight zone; a version of it without
these has none of them. A program that cannot go on is a fault, whatever an engine draws then. -/
def Hinting.start? (f : Font) (instance_ : Array Int) (rendering : Rendering := {}) (work : Nat := 1000000) : Read (Option Hinting) := do
  let .trueType source ← f.outlines instance_ | return none
  let (_, profile?) ← f.maxp
  let of (field : MaxpTrueType → Nat) : Nat := (profile?.map field).getD 0
  let head ← f.head
  let env : Env := { program := .font, ppemX := 0, ppemY := 0, pointSize := 0, unitsPerEm := head.unitsPerEm, rendering, axes := instance_, numFunctions := of (·.maxFunctionDefs) }
  let program (name : String) : Read Bytes := return (← f.table? (.of name)).getD default
  let values ← controlValues f instance_
  let numTwilight := of (·.maxTwilightPoints)
  let start : Machine := { storage := .replicate (of (·.maxStorage)) none, controlValues := values.map fun _ => 0, twilight := .twilight numTwilight, work }
  let (_, machine) ← outcome ((runProgram (← program "fpgm") env).run start)
  return some { source, env, machine, values, program := ← program "prep", isWhole := head.flags.testBit 3, numTwilight, work }

/-- A font at a size (`ttch01#converting-funits-to-pixels`, `ttch01#display-device-characteristics`): the program for control values, over these in pixels, with the
twilight zone and the graphics state as they are at the beginning (`ttch01#the-control-value-program`). It can come behind one for another size: functions and
instructions that this run defines no more are those of the run before (`ttch01#the-control-value-program`), and the storage keeps what it had, as it
"may" (`ttch01#glyph-programs-and-persistence`). -/
def Hinting.atSize (h : Hinting) (options : FitOptions) : Read Hinting := do
  let size (x : Rat) : Rat := if h.isWhole then ((x + 1 / 2).floor : Rat) else x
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
  zone : Zone := {}
  /-- The words of `SCANCTRL` and `SCANTYPE` after its program. -/
  scanControl : Nat := 0
  scanType : Nat := 0
deriving Inhabited

/-- How many points of a zone belong to its outline. -/
def FittedGlyph.size (g : FittedGlyph) : Nat := g.zone.current.size - 4

/-- The program of a glyph over its points (`ttch01#the-graphics-state`): the graphics state begins again, also for a glyph without a program, the original outline
is that before the program, and nothing is touched. The storage and the control values go on to the glyph that this one is a part of
(`ttch01#glyph-programs-and-persistence:3,4`). -/
def Hinting.instruct (h : Hinting) (m : Machine) (code : Bytes) (isComposite : Bool) (z : Zone) : Read (FittedGlyph × Machine) := do
  let z := { z with original := z.current, touched := .replicate z.current.size (false, false) }
  let g := h.machine.graphics.forGlyph
  if code.size = 0 ∨ g.inhibitsGlyphs then return ({ zone := z, scanControl := g.scanControl, scanType := g.scanType }, m)
  let (_, m) ← outcome ((runProgram code { h.env with program := .glyph isComposite }).run { m with glyph := z, graphics := g })
  return ({ zone := m.glyph, scanControl := m.graphics.scanControl, scanType := m.graphics.scanType }, m)

/-- The points of a glyph in pixels. -/
def Hinting.scale (h : Hinting) (points : Array (Rat × Rat)) : Array Vector :=
  points.map fun (x, y) => (nearestOf (x * h.env.ppemX * 64 / h.env.unitsPerEm), nearestOf (y * h.env.ppemY * 64 / h.env.unitsPerEm))

/-- A glyph, fitted (`glyf#composite-glyph-description`): a simple one is scaled and its program runs. Of a composite one each component is fitted by itself,
turned and put to its place, which goes to whole pixels with ROUND_XY_TO_GRID; then its own program runs over all points. -/
def Hinting.glyph (h : Hinting) : (nesting : Nat) → (parents : List Nat) → (glyph : Nat) → Machine → Read (FittedGlyph × Machine)
  | 0, _, _, _ => .error (.limit "composite glyphs inside of each other")
  | nesting + 1, parents, glyph, m => do
    if parents.contains glyph then throw "a composite glyph inside of itself"
    let s := h.source
    match ← s.glyphs.get glyph with
    | none =>
      let (points, _) ← s.vary glyph #[] (← s.phantoms glyph 0 0) h.work
      let own := h.scale points
      h.instruct m default false { original := own, current := own, isOn := .replicate 4 true }
    | some ⟨header, shape, _⟩ =>
      let own ← s.phantoms glyph header.xMin header.yMax
      match shape with
      | .simple g =>
        let (points, _) ← s.vary glyph g.endPtsOfContours (g.points.map (fun p => (p.x, p.y)) ++ own) (h.work + 10 * g.points.size)
        let points := h.scale points
        h.instruct m g.instructions false { original := points, current := points, isOn := g.points.map (·.onCurve) ++ .replicate 4 true, ends := g.endPtsOfContours }
      | .composite g =>
        let offsets := g.components.map fun c => match c.placement with
          | .offset x y => (x, y)
          | .points .. => (0, 0)
        let (moved, _) ← s.vary glyph #[] (offsets ++ own) h.work
        let n := offsets.size
        let mut phantoms := h.scale (moved.extract n (n + 4))
        let mut whole : Zone := {}
        let mut m := m
        for k in [0:n] do
          let c := g.components[k]!
          let (part, after) ← h.glyph nesting (glyph :: parents) c.glyph m
          m := after
          let size := part.size
          let turn (v : Vector) : Vector :=
            (nearest (c.xscale * v.1 + c.scale10 * v.2) 0x4000, nearest (c.scale01 * v.1 + c.yscale * v.2) 0x4000)
          let points := (part.zone.current.extract 0 size).map turn
          let offset : Vector ← match c.placement with
            | .points inParent inChild =>
              match (whole.current ++ phantoms)[inParent]?, (points ++ part.zone.current.extract size (size + 4))[inChild]? with
              | some p, some q => pure (minus p q)
              | _, _ => throw "a component is placed by a point that is not there"
            | .offset .. =>
              let (x, y) := moved[k]!
              let unit (v : Int) : Rat := mkRat v 0x4000
              let (x, y) := if c.scaledComponentOffset ∧ !c.unscaledComponentOffset then (unit c.xscale * x + unit c.scale10 * y, unit c.scale01 * x + unit c.yscale * y) else (x, y)
              let v := (h.scale #[(x, y)])[0]!
              pure (if c.roundXYToGrid then (nearest v.1 64 * 64, nearest v.2 64 * 64) else v)
          let points := points.map fun v => (v.1 + offset.1, v.2 + offset.2)
          let start := whole.current.size
          whole := { whole with original := whole.original ++ points, current := whole.current ++ points, isOn := whole.isOn ++ part.zone.isOn.extract 0 size
                                ends := whole.ends ++ part.zone.ends.map (· + start) }
          -- the metrics of a component are its phantom points after its program
          if c.useMyMetrics then phantoms := part.zone.current.extract size (size + 4)
        let all := whole.current ++ phantoms
        h.instruct m g.instructions true { whole with original := all, current := all, isOn := whole.isOn ++ .replicate 4 true }

/-- A glyph, and the font for the next one. Each glyph has its own work, and begins with the storage and the control values of the control value program, whatever
the one before did with them, as an implementation "may" have it; the points of the twilight zone stay as that one left them until there is another size
(`ttch01#glyph-programs-and-persistence:2`). -/
def Hinting.fit (h : Hinting) (glyph : Nat) (nesting : Nat := 100) : Read (FittedGlyph × Hinting) := do
  let (g, m) ← h.glyph nesting [] glyph { h.machine with work := h.work }
  return (g, { h with machine := { h.machine with twilight := m.twilight } })

/-- The outline of a fitted glyph in pixels, from its left phantom point on (`tt_instructing_glyphs#phantom-points`). -/
def FittedGlyph.outline (g : FittedGlyph) : Outline Rat :=
  let origin := (g.zone.current[g.size]?.getD (0, 0)).1
  { points := (Array.range g.size).map fun k =>
      let (x, y) := g.zone.current[k]!
      { x := mkRat (x - origin) 64, y := mkRat y 64, kind := if g.zone.isOn[k]! then .on else .quadratic }
    ends := g.zone.ends }

/-- Its advances in pixels, across and down: from the first phantom point to the second, and from the third to the fourth. These are the widths of the
device. -/
def FittedGlyph.advances (g : FittedGlyph) : Rat × Rat :=
  let at_ (k : Nat) : Vector := g.zone.current[g.size + k]?.getD (0, 0)
  (mkRat ((at_ 1).1 - (at_ 0).1) 64, mkRat ((at_ 2).2 - (at_ 3).2) 64)

/-- A glyph whose advance width is another one, in 1/64 of a pixel. -/
def FittedGlyph.withWidth (g : FittedGlyph) (width : Int) : FittedGlyph :=
  let start := (g.zone.current[g.size]?.getD (0, 0)).1
  { g with zone := { g.zone with current := g.zone.current.modify (g.size + 1) fun v => (start + width, v.2) } }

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
(`docs/open-points.md`). -/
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
of the glyph has chosen. `left` and `bottom` are the first column and row. -/
def TrueType.FittedGlyph.bitmap (g : FittedGlyph) (options : FitOptions) (left bottom : Int) (width height : Nat) : Read (Array (Array Bool)) := do
  let isOn := Scan.isDropoutOn g.scanControl options.ppemY options.isRotated (options.ppemX ≠ options.ppemY)
  -- a path has y down, and the rules of the scan converter speak of the bottom
  let up ← g.outline.pathBy { middle := fun a b => (a + b) / 2, place := fun x y => ⟨x, y⟩ }
  return Scan.convert up (if isOn then Scan.dropout? g.scanType else none) left bottom width height

end Fonts
