import Fonts.Cordic
import Fonts.TrueType.Glyph
import Fonts.Variations.Metrics
import Fonts.Variations.Tuple

/-!
# TrueType glyphs, exactly

What `glyf`, `gvar` and the metrics of a font say a glyph is at an instance: coordinates are rational numbers in units
of the font, and nothing is rounded. An engine rounds along the way, so what it makes of the same tables is another function.
-/

namespace Fonts.TrueType

/-! ## Deltas -/

/-- The delta that a point without one gets in one direction, from the nearest points before and after it that have one, each with its
coordinate and its delta (`gvar#inferred-deltas-for-un-referenced-point-numbers`).
[`gvar#inferred-deltas-for-un-referenced-point-numbers/26-28,32-34,36,37,45-49`] -/
def inferredDelta (before after : Int × Int) (coord : Int) : Rat :=
  if before.1 = after.1 then if before.2 = after.2 then before.2 else 0
  else
    let (low, high) := if before.1 < after.1 then (before, after) else (after, before)
    if coord ≤ low.1 then low.2
    else if coord ≥ high.1 then high.2
    else low.2 + ((coord - low.1 : Int) : Rat) / (high.1 - low.1 : Int) * (high.2 - low.2 : Int)

/-- The same in FreeType and skrifa, for deltas that are scaled already: how steep it goes from the one point to the other has 16 bits behind the point, and so has the way from the first one. -/
def inferredDelta16 (before after : Int × Rat) (coord : Int) : Rat :=
  if before.1 = after.1 then if before.2 = after.2 then before.2 else 0
  else
    let (low, high) := if before.1 < after.1 then (before, after) else (after, before)
    if coord ≤ low.1 then low.2
    else if coord ≥ high.1 then high.2
    else
      let steep := nearest16 ((high.1 + high.2 - (low.1 + low.2)) / (high.1 - low.1 : Int))
      low.1 + low.2 + nearest16 ((coord - low.1 : Int) * steep) - coord

/-- The deltas of all points in one direction: `explicit` for those that have one, and what follows from them for the
others of their contour, by `infer`. `ends` are the last points of the contours.
[`gvar#inferred-deltas-for-un-referenced-point-numbers/3,18-21,23,24,29`, `gvar#processing-the-gvar-table/14`] -/
def inferDeltasBy {α : Type} [Inhabited α] (infer : Int × α → Int × α → Int → Rat) (value : Option α → Rat) (ends : Array Nat) (coords : Array Int) (explicit : Array (Option α)) :
    Array Rat := Id.run do
  let mut deltas : Array Rat := explicit.map value
  let mut first := 0
  for last in ends do
    let touched := (Array.range (last + 1 - first)).filterMap fun k =>
      (explicit[first + k]?.join).map fun d => (first + k, coords[first + k]!, d)
    if let (some lowest, some highest) := (touched[0]?, touched.back?) then
      -- how many points with a delta are behind
      let mut passed := 0
      for p in [first : last + 1] do
        if (touched[passed]?.map (·.1)) = some p then passed := passed + 1
        else
          let before := if passed = 0 then highest else touched[passed - 1]!
          let after := (touched[passed]?).getD lowest
          deltas := deltas.set! p (infer before.2 after.2 coords[p]!)
    first := last + 1
  return deltas

def inferDeltas (ends : Array Nat) (coords : Array Int) (explicit : Array (Option Int)) : Array Rat := inferDeltasBy inferredDelta (fun d => (d.getD 0 : Int)) ends coords explicit

/-- What the variations of a glyph move its points by at an instance: `xs` and `ys` are the coordinates of the points,
the phantom points last. Points without deltas follow the others of their contour in a simple glyph, whose contours
end at `ends`; the components of a composite glyph do not, which has no such ends. It takes some `work`, and gives what is left of
it: each region is looked at for each axis, and has something for each point.
[`gvar#inferred-deltas-for-un-referenced-point-numbers/4,6-10,15,22,25,66`, `gvar#point-numbers-and-processing-for-composite-glyphs/11`, `gvar#processing-the-gvar-table/3-5,8,13`, `hvar#/7`,
`otvarcommonformats#differences-between-gvar-and-cvar-tables/10,12,14,15,17`, `otvarcommonformats#packed-point-numbers/2,6,35,36`,
`otvarcommonformats#processing-tuple-variation-store-data/5-8`, `otvarcommonformats#tuple-variation-store-header/6`, `otvaroverview#algorithm-for-interpolation-of-instance-values/6`,
`vvar#/8`] -/
def glyphDeltas (variations : Array TupleVariation) (instance_ : Array Int) (ends : Array Nat) (xs ys : Array Int) (work : Nat)
    (mostBits : Nat := mostBits) (rounding : Rounding := .exact) : Read (Array (Rat × Rat) × Nat) := do
  let mut work := work
  let mut sum : Array (Rat × Rat) := xs.map fun _ => (0, 0)
  for v in variations do
    let region ← v.region
    work ← spend work (region.size + xs.size)
    let scalar ← rounding.readScalar region.toList instance_.toList mostBits
    if scalar = 0 then continue
    let (points, deltas) ← v.deltas xs.size 2
    work ← spend work (2 * deltas[0]!.size)
    let all (coords deltas : Array Int) : Array Rat := match points with
      | none => deltas.map fun (d : Int) => scalar * d
      | some points => Id.run do
        let mut explicit : Array (Option Int) := coords.map fun _ => none
        for p in points, d in deltas do
          if p < explicit.size then explicit := explicit.set! p (some (explicit[p]!.getD 0 + d))
        return match rounding with
          | .exact => (inferDeltas ends coords explicit).map (scalar * ·)
          | .freeType | .skrifa => inferDeltasBy inferredDelta16 (·.getD 0) ends coords (explicit.map (·.map fun d => scalar * d))
    let dx := all xs deltas[0]!
    let dy := all ys deltas[1]!
    sum ← sum.mapIdxM fun k (x, y) => do
      return (← bounded mostBits (x + dx[k]!), ← bounded mostBits (y + dy[k]!))
  return (sum, work)

/-! ## Glyphs -/

/-- What the glyphs of a font are read from, and the instance: normalized coordinates in 1/16384, none of them for the
default. -/
structure Source where
  glyphs : Glyphs
  horizontal : Metrics
  vertical? : Option Metrics
  variations? : Option GlyphVariations
  instance_ : Array Int
  /-- How long a number can get. -/
  mostBits : Nat := mostBits
  rounding : Rounding := .exact
  /-- What `HVAR` and `VVAR` add to the advance of a glyph at the instance, for an engine and a font that has them. -/
  more? : Option (Nat → Read Rat) × Option (Nat → Read Rat) := (none, none)
  /-- Where the vertical phantom points of every glyph are without vertical metrics, and whether they are in the middle of the advance, as FreeType has them for instructions with ClearType. -/
  line : Int × Int := (0, 0)
  isCentered : Bool := false
deriving Inhabited

/-- A glyph in units of the font. -/
structure ExactGlyph where
  outline : Outline Rat := {}
  /-- The phantom points: where the glyph starts and where the next one does, horizontally and then vertically. -/
  phantoms : Array (Rat × Rat)
  /-- The same as the deltas move them, before an engine rounds them. -/
  moved : Array (Rat × Rat) := phantoms
deriving Inhabited

/-- A point of a glyph by its number: the phantom points come after the others.
[`glyf#composite-glyph-description/44`, `glyf#simple-glyph-description/6`] -/
def ExactGlyph.point? (g : ExactGlyph) (k : Nat) : Option (Rat × Rat) :=
  match g.outline.points[k]? with
  | some p => some (p.x, p.y)
  | none => g.phantoms[k - g.outline.points.size]?

namespace Source

/-- The phantom points of a glyph as its metrics give them. Without vertical metrics the vertical ones are at 0: what
they are then, the standard leaves open. Engines take the ascender and descender of the font (`Font.outlines`).
[`glyf#glyph-headers/14`, `gvar#introduction/14`, `head#/22,23`, `hmtx#/30,34,35`, `hvar#/5`, `otvaroverview#variation-data-tables-and-miscellaneous-requirements/33,37,38`,
`tt_instructing_glyphs#phantom-points/1,3,4`, `ttch01#funits-and-the-grid/17,18`, `vvar#/6`] -/
def phantoms (s : Source) (glyph : Nat) (xMin yMax : Int) : Read (Array (Int × Int)) := do
  let h ← s.horizontal.get glyph
  let x := xMin - h.bearing
  let middle : Int ← if s.isCentered then do
      let more : Rat ← match s.more?.1 with
        | some more => more glyph
        | none => pure 0
      pure ((h.advance + (more + 1 / 2).floor) % 0x10000 / 2)
    else pure 0
  let vertical ← match s.vertical? with
    | some m =>
      let v ← m.get glyph
      let y := yMax + v.bearing
      pure #[(middle, y), (middle, y - v.advance)]
    | none =>
      -- FreeType has 16 bits for how far the top is from the box of the glyph
      let more := if s.rounding = .freeType then wrap16 (s.line.1 - yMax) - (s.line.1 - yMax) else 0
      pure #[(middle, s.line.1 + more), (middle, s.line.2 + more)]
  return #[(x, 0), (x + h.advance, 0)] ++ vertical

/-- Points of a glyph and its phantom points, at the instance, and what is left of `work`.
[`gvar#point-numbers-and-processing-for-composite-glyphs/30`, `gvar#processing-the-gvar-table/1`] -/
def vary (s : Source) (glyph : Nat) (ends : Array Nat) (points : Array (Int × Int)) (work : Nat) :
    Read (Array (Rat × Rat) × Nat) := do
  let plain : Array (Rat × Rat) := points.map fun (x, y) => (x, y)
  let some v := s.variations? | return (plain, work)
  if s.instance_.all (· = 0) then return (plain, work)
  let b ← v.data glyph
  let work ← spend work b.size
  let (deltas, work) ← glyphDeltas (← v.read b) s.instance_ ends (points.map (·.1)) (points.map (·.2)) work s.mostBits s.rounding
  return (plain.mapIdx fun k (x, y) => (x + deltas[k]!.1, y + deltas[k]!.2), work)

/-- The phantom points of an instance. `own` are those of the default. Where `HVAR` or `VVAR` has the advances, FreeType leaves the first point of a direction there, and has the second one as far from it
as the advance is, in whole units and without a sign. Without these tables both engines round those of a glyph that has no points of its own, or other glyphs; skrifa rounds them with `HVAR` for every
glyph. -/
def sides (s : Source) (glyph : Nat) (isSimple : Bool) (own : Array (Int × Int)) (moved : Array (Rat × Rat)) : Read (Array (Rat × Rat)) := do
  match s.rounding with
  | .exact => return moved
  | .skrifa => return if isSimple && s.more?.1.isNone then moved else moved.map s.rounding.place
  | .freeType =>
    let moved := if isSimple then moved else moved.map s.rounding.place
    let pair (k : Nat) (more? : Option (Nat → Read Rat)) (advance : Int) (at_ : Int → Rat × Rat) : Read (List (Rat × Rat)) := do
      let some more := more? | return [moved[k]!, moved[k + 1]!]
      return [at_ 0, at_ ((advance + ((← more glyph) + 1 / 2).floor) % 0x10000)]
    let ((x, y), (x', y')) := (own[0]!, own[2]!)
    return ((← pair 0 s.more?.1 (own[1]!.1 - x) fun d => ((x + d : Int), y)) ++ (← pair 2 s.more?.2 (y' - own[3]!.2) fun d => (x', (y' - d : Int)))).toArray

/-- An offset that is scaled in FreeType and skrifa: across by how long the first row of the matrix is, and up by the second one, in whole units. FreeType does that for a component that has the flag not to
scale it as well, and with the deltas of an instance; skrifa adds these behind it, and has its own way to tell how long a row is. `own` is the offset of the font. -/
def scaledOffset16 (c : Component) (rounding : Rounding) (own : Int × Int) (offset : Rat × Rat) : Rat × Rat :=
  let long (a b : Int) : Int :=
    let (most, least) := (4 * max a.natAbs b.natAbs, 4 * min a.natAbs b.natAbs)
    if rounding = .skrifa then most + 3 * least / 8 else cordicLength (4 * a) (4 * b)
  let scaled (x : Rat) (a b : Int) : Rat := nearest16 (x * long a b / 0x10000 / 0x10000) * 0x10000
  if !c.scaledComponentOffset ∨ !c.hasTransform then offset
  else if rounding = .skrifa then
    if c.unscaledComponentOffset then offset
    else (scaled own.1 c.xscale c.scale10 + (offset.1 - own.1), scaled own.2 c.yscale c.scale01 + (offset.2 - own.2))
  else (scaled offset.1 c.xscale c.scale10, scaled offset.2 c.yscale c.scale01)

/-- A point of a component, or its offset, through its matrix.
[`glyf#composite-glyph-description/23,57-59,61`, `gvar#point-numbers-and-processing-for-composite-glyphs/19`] -/
def turn (c : Component) (p : Rat × Rat) : Rat × Rat :=
  let unit (x : Int) : Rat := mkRat x 0x4000
  (unit c.xscale * p.1 + unit c.scale10 * p.2, unit c.scale01 * p.1 + unit c.yscale * p.2)

/-- The offset of a component in the glyph that it is in: `own` is that of the font, and `offset` that of the instance. With both flags it is as with none, which is not to scale
(`glyf#composite-glyph-description/75`, `:7`).
[`glyf#composite-glyph-description/24,41,54,71-75`, `glyf/Component Glyph flags/17,18`, `gvar#point-numbers-and-processing-for-composite-glyphs/43`] -/
def offsetOf (c : Component) (rounding : Rounding) (own : Int × Int) (offset : Rat × Rat) : Rat × Rat := match rounding with
  | .exact => if c.scaledComponentOffset ∧ !c.unscaledComponentOffset then turn c offset else offset
  | .freeType | .skrifa => scaledOffset16 c rounding own offset

/-- A component where the composite glyph wants it: `whole` is that glyph so far, and `offset` is where the instance has the
component, if the font gives an offset.
[`glyf#composite-glyph-description/20,36,39,43,45,46,48,53`, `gvar#point-numbers-and-processing-for-composite-glyphs/10,16,20,37-42`] -/
def place (c : Component) (offset : Rat × Rat) (whole part : ExactGlyph) (mostBits : Nat := Fonts.mostBits) (rounding : Rounding := .exact) : Read (Outline Rat) := do
  let (dx, dy) ← match c.placement with
    | .offset x y => pure (offsetOf c rounding (x, y) offset)
    | .points inParent inChild =>
      match whole.point? inParent, part.point? inChild with
      | some p, some q =>
        let q := turn c q
        pure (p.1 - q.1, p.2 - q.2)
      | _, _ => throw "a component is placed by a point that is not there"
  let points ← part.outline.points.mapM fun p => do
    let (x, y) := turn c (p.x, p.y)
    return { p with x := ← bounded mostBits (x + dx), y := ← bounded mostBits (y + dy) }
  return { part.outline with points }

/-- Whether a component is turned: the x axis does not stay where it is, or both axes point the other way.
[`glyf#composite-glyph-description/70`] -/
def isTurned (c : Component) : Bool := c.scale01 ≠ 0 ∨ c.xscale < 0 ∧ c.yscale < 0

/-- The glyph, and what is left of `work`, which counts numbers that are read and computed: 1 for a glyph and for each point that is read,
what its variations take, and 8 for each point of a component when it is placed. `nesting` is how many glyphs can still be inside of each
other, and `parents` are those around this one: none of them is inside of itself (`glyf#composite-glyph-description/8`).
[`glyf#composite-glyph-description/6,7,17,18,40,47,66,69`, `glyf/Component Glyph flags/11,12`, `gvar#inferred-deltas-for-un-referenced-point-numbers/5`,
`gvar#point-numbers-and-processing-for-composite-glyphs/3,5,8,12,13,21-24,31-36,44-46`, `gvar#processing-the-gvar-table/10,11`, `gvar#the-glyphvariationdata-table-array/10`,
`otvarcommonformats#processing-tuple-variation-store-data/1,2`] -/
def glyph (s : Source) : (nesting : Nat) → (parents : List Nat) → (glyph work : Nat) → Read (ExactGlyph × Nat)
  | 0, _, _, _ => .error (.limit "composite glyphs inside of each other")
  | nesting + 1, parents, glyph, work => do
    let work ← spend work 1
    if parents.contains glyph then throw "a composite glyph inside of itself"
    match ← s.glyphs.get glyph with
    | none =>
      let own ← s.phantoms glyph 0 0
      let (phantoms, work) ← s.vary glyph #[] own work
      return ({ phantoms := ← s.sides glyph false own phantoms, moved := phantoms }, work)
    | some ⟨header, shape, _⟩ =>
      let own ← s.phantoms glyph header.xMin header.yMax
      match shape with
      | .simple g =>
        let n := g.points.size
        let work ← spend work n
        let (points, work) ← s.vary glyph g.endPtsOfContours (g.points.map (fun p => (p.x, p.y)) ++ own) work
        return ({
          outline := {
            points := g.points.mapIdx fun k p =>
              { x := points[k]!.1, y := points[k]!.2, kind := if p.onCurve then .on else .quadratic }
            ends := g.endPtsOfContours }
          phantoms := ← s.sides glyph true own (points.extract n (n + 4)), moved := points.extract n (n + 4) }, work)
      | .composite g =>
        -- the numbers of points are those of the components (`gvar#point-numbers-and-processing-for-composite-glyphs`)
        let (moved, work) ← s.vary glyph #[] (g.offsets ++ own) work
        let n := g.components.size
        -- the first two phantom points move across only, and the other two up and down only
        -- (`gvar#point-numbers-and-processing-for-composite-glyphs`)
        let phantoms := own.mapIdx fun k (x, y) => if k < 2 then (moved[n + k]!.1, (y : Rat)) else ((x : Rat), moved[n + k]!.2)
        let mut whole : ExactGlyph := { phantoms := ← s.sides glyph false own phantoms, moved := phantoms }
        let mut work := work
        for h : k in [0:g.components.size] do
          let c := g.components[k]
          -- the text leaves open what USE_MY_METRICS does with a component that is turned
          if c.useMyMetrics ∧ isTurned c then throw "the metrics of a component that is turned"
          let (part, left) ← s.glyph nesting (glyph :: parents) c.glyph work
          work ← spend left (8 * part.outline.points.size)
          let placed ← place c (s.rounding.place moved[k]!) whole part s.mostBits s.rounding
          -- apart, so that nothing else holds the arrays while they grow
          let { outline, phantoms, moved } := whole
          whole := { outline := outline.append placed, phantoms := if c.useMyMetrics then part.phantoms else phantoms, moved := if c.useMyMetrics then part.moved else moved }
        return (whole, work)

/-- The same font without the variations of its glyphs. -/
def withoutVariations (s : Source) : Source := { s with variations? := none }

/-- What reads the glyphs of a font gives at its default instance what it gives for the font without variations: the same glyph, or
the same reason why there is none. -/
def IsPlainAtDefault (glyph : Source → Nat → List Nat → Nat → Nat → Read (ExactGlyph × Nat)) : Prop :=
  ∀ s : Source, s.instance_.all (· = 0) = true → ∀ nesting, glyph s nesting = glyph s.withoutVariations nesting

/-- spec 064 FR3: a glyph at the default instance is the glyph without its variations, whatever its deltas are. A `gvar` that does not
fit to the font is refused before, at every instance (`Font.glyphVariations?`, FR1). -/
theorem glyph_default : IsPlainAtDefault glyph := by
  intro s h nesting
  have vary : s.vary = s.withoutVariations.vary := by
    funext glyph ends points work
    unfold Source.vary withoutVariations
    cases s.variations? <;> simp only [h, ite_true]
  induction nesting with
  | zero => funext parents glyph work; unfold Source.glyph; rfl
  | succ nesting ih =>
    funext parents glyph work
    unfold Source.glyph
    rw [ih, vary]
    rfl

end Source

end Fonts.TrueType
