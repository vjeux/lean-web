import Fonts.Gen.Hints
import Fonts.Gen.Post
import Fonts.Interpreter.Engine.Beside
import Fonts.Interpreter.Fit

/-!
# Glyphs as engines fit them

How FreeType and skrifa run the programs of a font, and how they put the parts of a glyph together behind that. It is `Interpreter.Fit` with what the pages leave to them, or what they do otherwise
(`docs/disagreements.md`): each size begins with the font program, a program that cannot go on leaves what it has moved, the four phantom points go to whole pixels before a program runs, and an old font keeps the
advances that it has without one.
-/

namespace Fonts.TrueType.Engine

/-! ## Fonts -/

/-- What FreeType takes a font to want with ClearType at a size, whether pixels are smoothed up and down and whether glyphs are fitted: what version 1 of `gasp` says, and else the first above 20 pixels and the
second always, or only the first in a font whose `maxp` has no instructions for glyphs. -/
structure Wishes where
  ranges : List Hints.GaspRange
  hasInstructions : Bool

def Wishes.of (f : Font) (mostInstructions : Nat) : Wishes :=
  let ranges : Read (List Hints.GaspRange) := do
    let some (_, g) ← f.known? (.of "gasp") Hints.GaspHeader.read | return []
    if g.version = 1 then return (← g.gaspRanges.toArray).toList else return []
  { ranges := ranges.toOption.getD [], hasInstructions := mostInstructions ≠ 0 }

def Wishes.at (w : Wishes) (ppem : Int) : Bool × Bool := match w.ranges.find? fun r => ppem ≤ (r.rangeMaxPPEM : Int) with
  | some r => (r.rangeGaspBehavior.testBit 3, r.rangeGaspBehavior.testBit 2)
  | none => (!w.hasInstructions || ppem > 20, w.hasInstructions)

/-- The advances in whole pixels that `hdmx` has for each of its sizes (`hdmx#`), as engines read it: FreeType leaves it for a font whose advances are all the same, and one whose records have another length than they should. -/
structure Widths where
  /-- So many pixels for an em, each with the advances of the glyphs. -/
  records : List (Nat × Elems Nat)

def Widths.of (f : Font) (r : Fonts.Rounding) : Widths :=
  let records : Read (List (Nat × Elems Nat)) := do
    let some b ← f.table? (.of "hdmx") | return []
    let count ← f.numGlyphs
    let h ← Hints.HdmxHeader.read count b
    if r = .freeType then
      if (← b.u32 4) ≠ (count + 5) / 4 * 4 then return []
      if let some post := ← f.table? (.of "post") then if (← Post.PostHeader.read post).isFixedPitch ≠ 0 then return []
    return (← h.records.toArray).toList.map fun r => (r.pixelSize, r.widths)
  { records := records.toOption.getD [] }

/-- Those at a size, of which the first record counts. -/
def Widths.at? (w : Widths) (ppem : Int) : Option (Elems Nat) := (w.records.find? fun (size, _) => (size : Int) = ppem).map (·.2)

/-- A machine with the notes that another one has made since. -/
def noted (m after : Machine) : Machine := { m with kept.notes := after.kept.notes, kept.steps := after.kept.steps }

/-- A font for its programs, at one size. -/
structure Fitter where
  source : Source
  env : Env
  /-- The machine before the font program, and behind the one for control values. -/
  start : Machine
  machine : Machine := start
  fontProgram : Bytes
  program : Bytes
  /-- The control values of the font in its units. -/
  values : Array Rat
  /-- Whether an em has a whole number of pixels: bit 3 of `flags` in `head`. -/
  isWhole : Bool
  numGlyphs : Nat
  wishes : Wishes
  /-- The advances of `hdmx`, and those at the size of the font. -/
  widths : Widths
  ownWidths? : Option (Elems Nat) := none
  /-- How an instruction is done: `stepBeside` also notes what the pages have otherwise. -/
  step : Run Unit := step

/-- A font at a size. Both engines begin with the font program, which knows the size. Of what it does FreeType keeps the functions alone, and it runs before FreeType knows how glyphs are drawn; in skrifa all of it
stays, also what it left on the stack, and nothing goes across in it. -/
def Fitter.atSize (h : Fitter) (options : FitOptions) : Read Fitter := do
  let size (x : Rat) : Rat := if h.isWhole then ((x + 1 / 2).floor : Rat) else x
  let (ppemX, ppemY, r) := (size options.ppemX, size options.ppemY, h.env.numbers)
  let isFreeType := r = .freeType
  let (isSymmetric, isToFit) := h.wishes.at (pixels ppemY)
  let drawn := options.rendering
  let rendering := if isFreeType then { drawn with isSymmetric } else drawn
  let env : Env := { h.env with program := .controlValue, ppemX, ppemY, rendering }
  let env := { env with pointSize := options.pointSize?.getD (mostPixels env) }
  let source := { h.source with isCentered := isFreeType && drawn.isClearType && drawn.isGrayClearType }
  -- skrifa has the advances of `hdmx` only for a size that was asked for without a fraction
  let h := { h with source, ownWidths? := if isFreeType ∨ options.ppemX.den = 1 then h.widths.at? (pixels ppemX) else none }
  let controlValues := h.values.map (controlValueAt r (largest env))
  -- a glyph that is not to be fitted has the size that was asked for, without bit 3 of `flags`
  let asked := { env with ppemX := options.ppemX, ppemY := options.ppemY }
  -- FreeType runs no program for stripes side by side in a font that does not want it
  if isFreeType && drawn.isClearType && !drawn.isGrayClearType && !drawn.isVertical && !isToFit then
    return { h with env := asked, machine := { h.start with graphics := { inhibitsGlyphs := true } } }
  let first : Rendering := if isFreeType then { version := drawn.version, isClearType := drawn.version ≥ 40, isGrayClearType := drawn.version ≥ 40, isSymmetric } else rendering
  let (fault?, m) := execute h.fontProgram { env with program := .font, rendering := first } (if isFreeType then h.start else { h.start with controlValues, kept.isBackward := true }) (step := h.step)
  if let some fault := fault? then .error fault
  let m := if isFreeType then
      { noted h.start m with controlValues, functions := m.functions, definitions := m.definitions, twilight := { h.start.twilight with touched := m.twilight.touched } }
    else { m with graphics := { m.graphics.forGlyph with rounding? := some .toGrid }, kept.isBackward := false }
  let (fault?, m) := execute h.program env m (keepsStack := !isFreeType) (step := h.step)
  if let some fault := fault? then .error fault
  return { h with env := if !isFreeType && m.graphics.inhibitsGlyphs then asked else env, machine := m }

/-- A font for an engine at its first size. `maxp` says how much there is of all; an engine has four points more in the twilight zone, as many as a glyph has behind its own, a larger stack, and FreeType has 64
functions at least. -/
def Fitter.of? (f : Font) (instance_ : Array Int) (r : Fonts.Rounding) (options : FitOptions) (step : Run Unit := Engine.step) : Read (Option Fitter) := do
  let .trueType source ← f.outlines instance_ (rounding := r) | return none
  let (_, profile?) ← f.maxp
  let of (field : MaxpTrueType → Nat) : Nat := (profile?.map field).getD 0
  let head ← f.head
  let numGlyphs ← f.numGlyphs
  let values ← controlValues f instance_ r
  let (stack, functions) := (of (·.maxStackElements), of (·.maxFunctionDefs))
  let env : Env := { (default : Env) with
    unitsPerEm := head.unitsPerEm, axes := instance_, numbers := r, numFunctions := if r = .freeType ∧ profile?.isSome then max 64 functions else functions
    allowed := { stack := stack + if r = .freeType then max (stack / 2) 128 else 32, instructions := of (·.maxInstructionDefs), loops := mostLoops r 0 values.size numGlyphs } }
  let program (name : String) : Read Bytes := return (← f.table? (.of name)).getD default
  let mostTwilight := min (of (·.maxTwilightPoints)) 0xFFFB + 4
  let new := Machine.new (of (·.maxStorage)) (values.map fun _ => 0) mostTwilight 0
  let start := { new with kept.mostTwilight := mostTwilight }
  let h : Fitter := {
    source, env, start, values, numGlyphs, fontProgram := ← program "fpgm", program := ← program "prep", isWhole := head.flags.testBit 3
    wishes := .of f (of (·.maxSizeOfInstructions)), widths := .of f r, step }
  some <$> h.atSize options

/-! ## Glyphs -/

/-- Whether a font is an old one for ClearType: it has not said that it knows it. -/
def isOld (drawn : Rendering) (g : Graphics) : Bool := drawn.isClearType && (drawn.isLinear || !g.isNativeClearType)

/-- The marks of some points, from a place in the list of all points on. -/
private def marked (all : Array (Bool × Bool)) (start : Nat) (own : Array (Bool × Bool)) : Array (Bool × Bool) :=
  (all ++ .replicate (start - all.size) (false, false)).extract 0 start ++ own ++ all.extract (start + own.size) all.size

/-- The program of a glyph over its points, which begins with the graphics state that the one for control values left, but rounds to the grid again. In FreeType what a part of a glyph says of ClearType, and what
it does with storage, control values and the twilight zone, counts for the parts behind it; in skrifa each begins with what the program for control values left.

The phantom points go to whole pixels before: in FreeType across for the first two and up for the others, also in a glyph without a program that has points of its own. In an old font they are as they were behind
that; `kept?` are the first two, where these are not the ones of the program. FreeType takes them for touched if the last point was that had their place in the list of all points, where the ones of this glyph begin
at `start`. -/
def Fitter.instruct (h : Fitter) (m : Machine) (code : Bytes) (isComposite : Bool) (z : Zone) (start : Nat) (kept? : Option (Array Vector) := none) : Read (FittedGlyph × Machine) := do
  let (n, r, drawn) := (z.current.size, h.env.numbers, h.env.rendering)
  let isFreeType := r = .freeType
  let g := { h.machine.graphics.forGlyph with rounding? := some .toGrid }
  let m := if !isFreeType then { noted h.machine m with kept.isBackward := isOld drawn g }
    else if isComposite then m else { m with kept.marks := marked m.kept.marks start (.replicate (n - 4) (false, false)) }
  let answer (z : Zone) (own : Graphics) (phantoms : Array Vector) : FittedGlyph :=
    { zone := { z with current := z.current.extract 0 (n - 4) ++ phantoms }, scanControl := own.scanControl, scanType := own.scanType }
  let phantoms := z.current.extract (n - 4) n
  -- a glyph that is made of others and has no program is as it is, and in FreeType one that has no points as well
  if g.inhibitsGlyphs ∨ isComposite ∧ code.size = 0 ∨ n = 4 ∧ (isFreeType ∨ code.size = 0) then return (answer z g phantoms, m)
  let whole (x : Int) : Int := (x + 32) / 64 * 64
  let onGrid := phantoms.mapIdx fun k v => if !isFreeType then (whole v.1, whole v.2) else if k < 2 then (whole v.1, v.2) else (v.1, whole v.2)
  let kept := (kept?.map (· ++ phantoms.extract 2 4)).getD phantoms
  if code.size = 0 then
    -- skrifa goes by what the font said here, whether its own values count or not
    let isBackward := if isFreeType then m.kept.isBackward else isOld drawn h.machine.graphics
    return (answer z g (if isBackward then kept else onGrid), m)
  let touched := .replicate (n - 4) (false, false) ++ (Array.range 4).map fun k => m.kept.marks[start + n - 4 + k]?.getD (false, false)
  let z := { z with original := z.current, current := z.current.extract 0 (n - 4) ++ onGrid, touched }
  let env := { h.env with program := .glyph isComposite, allowed.loops := mostLoops r n h.values.size h.numGlyphs }
  let (_, m) := execute code env { m with glyph := z, graphics := g } (step := h.step)
  let m := if isFreeType then { m with kept.marks := marked m.kept.marks start m.glyph.touched } else m
  return (answer m.glyph m.graphics (if m.kept.isBackward then kept else m.glyph.current.extract (n - 4) n), m)

/-- Whether an engine takes the font for one of its instances, which changes how it scales (`place`). -/
def Fitter.isVaried (h : Fitter) : Bool := h.env.axes.any (· ≠ 0) && (h.env.numbers = .freeType || h.source.variations?.isSome)

/-- The points of a glyph in pixels. What has whole units, as the offsets of components, is scaled without fractions of them. -/
def Fitter.scale (h : Fitter) (points : Array (Rat × Rat)) (isWhole : Bool := false) : Array Vector :=
  let ((across, up), isVaried) := (scales h.env, h.isVaried && !isWhole)
  points.map fun (x, y) => (place h.env.numbers isVaried across x, place h.env.numbers isVaried up y)

/-- The phantom points of a glyph without points of its own in pixels. FreeType leaves the height of the first two in units of the font, for it takes that for 0; an instance can have another one. -/
def Fitter.scaleSides (h : Fitter) (sides : Array (Rat × Rat)) : Array Vector :=
  let isFreeType := h.env.numbers = .freeType
  (h.scale sides true).mapIdx fun k v => if isFreeType ∧ k < 2 then (v.1, sides[k]!.2.floor) else v

/-- A glyph, fitted: a simple one is scaled and its program runs. Of a composite one each component is fitted by itself, turned and put to its place, and then its own program runs over all points. `start` is how many
points there are before it in the glyph that it is a part of. -/
def Fitter.glyph (h : Fitter) : (nesting : Nat) → (parents : List Nat) → (start glyph : Nat) → Machine → Read (FittedGlyph × Machine)
  | 0, _, _, _, _ => .error (.limit "composite glyphs inside of each other")
  | nesting + 1, parents, start, glyph, m => do
    if parents.contains glyph then throw "a composite glyph inside of itself"
    let (s, r) := (h.source, h.env.numbers)
    let isFreeType := r = .freeType
    let work := 1000000
    match ← s.glyphs.get glyph with
    | none =>
      let own ← s.phantoms glyph 0 0
      let (points, _) ← s.vary glyph #[] own work
      -- skrifa varies only the first two of a glyph without points
      let points := if isFreeType then points else points.extract 0 2 ++ (own.extract 2 4).map fun (x, y) => ((x : Rat), (y : Rat))
      h.instruct m default false { current := h.scaleSides (← s.sides glyph false own points) } start
    | some ⟨header, shape, _⟩ =>
      let own ← s.phantoms glyph header.xMin header.yMax
      match shape with
      | .simple g =>
        let n := g.points.size
        let (points, _) ← s.vary glyph g.endPtsOfContours (g.points.map (fun p => (p.x, p.y)) ++ own) (work + 10 * n)
        let sides ← s.sides glyph true own (points.extract n (n + 4))
        let points := points.extract 0 n ++ sides
        -- with `HVAR` FreeType has whole units for the first two phantom points
        let kept? := if isFreeType && s.more?.1.isSome then some (h.scale (sides.extract 0 2) true) else none
        h.instruct m g.instructions false (start := start) (kept? := kept?) {
          current := h.scale points, isOn := g.points.map (·.onCurve) ++ .replicate 4 true, ends := g.endPtsOfContours, units := points.map fun (x, y) => ((x + 1 / 2).floor, (y + 1 / 2).floor) }
      | .composite g =>
        let (moved, _) ← s.vary glyph #[] (g.offsets ++ own) work
        let n := g.components.size
        let mut phantoms := h.scaleSides (← s.sides glyph false own (moved.extract n))
        let mut all : Zone := {}
        let mut m := m
        for k in [0:n] do
          let c := g.components[k]!
          let before := all.current.size
          let (part, after) ← h.glyph nesting (glyph :: parents) (start + before) c.glyph m
          m := after
          let size := part.size
          let turn (v : Vector) : Vector :=
            let sum (a b : Int) : Int := cut r (times r v.1 (4 * a) + times r v.2 (4 * b))
            (sum c.xscale c.scale10, sum c.scale01 c.yscale)
          let points := if c.hasTransform then part.points.map turn else part.points
          let offset : Vector ← match c.placement with
            | .points inParent inChild =>
              match (all.current ++ phantoms)[inParent]?, (points ++ part.phantoms)[inChild]? with
              | some p, some q => pure (minus r p q)
              | _, _ => throw "a component is placed by a point that is not there"
            | .offset x y =>
              let v := (h.scale #[Source.offsetOf c s.rounding (x, y) (s.rounding.place moved[k]!)] true)[0]!
              let onGrid (x : Int) : Int := (x + 32) / 64 * 64
              -- with ClearType it goes to whole pixels up and down alone, and in skrifa for black and white as well
              let isAcross := isFreeType && !h.env.rendering.isClearType
              pure (if c.roundXYToGrid ∧ !h.machine.graphics.inhibitsGlyphs then (if isAcross then onGrid v.1 else v.1, onGrid v.2) else v)
          all := { all with current := all.current ++ points.map fun v => (cut r (v.1 + offset.1), cut r (v.2 + offset.2)), isOn := all.isOn ++ part.zone.isOn.extract 0 size
                            ends := all.ends ++ part.zone.ends.map (· + before) }
          -- the metrics of a component are its phantom points after its program
          if c.useMyMetrics then phantoms := part.phantoms
        let current := all.current ++ phantoms
        h.instruct m g.instructions true { all with current, units := current, isOn := all.isOn ++ .replicate 4 true } start

/-- A glyph, and the font for the next one. In FreeType the points of the twilight zone stay as a glyph left them, and the marks of all points, and a font whose values are not to count has said nothing of ClearType,
or of glyphs that are not to be fitted, from the second glyph on. Advances have whole pixels, and are those of `hdmx` if a font has any, unless it is an old one for ClearType. -/
def Fitter.fit (h : Fitter) (glyph : Nat) (nesting : Nat := mostNesting) : Read (FittedGlyph × Fitter) := do
  let (drawn, g) := (h.env.rendering, h.machine.graphics)
  let isFreeType := h.env.numbers = .freeType
  -- FreeType goes by the values that count, and skrifa by what the font said
  let isBackward := isOld drawn (if isFreeType then g.forGlyph else g)
  let (own, m) ← h.glyph nesting [] 0 glyph { h.machine with kept.isBackward := isBackward, kept.mostTwilight := h.start.kept.mostTwilight }
  -- a glyph begins at its left side, by numbers of the engine
  let left := own.phantoms[0]!.1
  let own := { own with zone := { own.zone with current := own.zone.current.map fun (x, y) => (cut h.env.numbers (x - left), y) } }
  let width := (own.advances.1 * 64).num
  let width? := if isBackward ∨ g.inhibitsGlyphs then none else h.ownWidths?.bind fun widths => (widths.get glyph).toOption
  -- one in the middle between two goes up, and for a glyph that is not fitted away from 0 in skrifa
  let whole := if isFreeType ∨ !g.inhibitsGlyphs then (width + 32) / 64 else nearest width 64
  let own := own.withWidth (((width?.map fun (w : Nat) => (w : Int)).getD whole) * 64)
  let next := noted h.machine m
  if !isFreeType then return (own, { h with machine := next })
  return (own, { h with machine := { next with twilight := m.twilight, kept.marks := m.kept.marks, graphics := if g.ignoresControlValueProgram then {} else g } })

end Fonts.TrueType.Engine
