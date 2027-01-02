import Fonts.Color.Line
import Fonts.Glyph
import Fonts.Variations.Metrics
import Fonts.Gen.Svg

/-!
# Color glyphs

What the page `colr` says of a glyph with colors: layers with one color each in version 0 of the table, and in version 1 a graph of paints. The
graph is read into a tree at an instance (`Paint.build`), where a paint that is not well formed is nothing; the tree says whether what it
paints is bounded, and which color a point has (`Painting.color`).
-/

namespace Fonts.Colr

open Raster

/-! ## Values of an instance (`colr#colr-table-and-opentype-font-variations`) -/

/-- What paints are read with.
[`colr#overview/20-22`] -/
structure Source where
  table : Bytes
  layers? : Option LayerList
  glyphs? : Option BaseGlyphList
  palette : Palette
  instance_ : Coordinates
  store? : Option ItemVariations
  map? : Option DeltaSetIndexMap
  clips? : Option ClipList
  /-- How many glyphs the font has, and the outline of one at the instance, in design units. -/
  numGlyphs : Nat
  outline : Nat → Read Path
  /-- How many paints a glyph can have, counted as often as they are used: a limit of this library, as the depth of the graph is. A graph of a hundred levels whose paints each use
  the next one twice has more than any memory can hold. -/
  mostPaints : Nat := 100000

/-- What the value with a place in a table changes by. Its row is that of the map, the last one for a number that is too large
(`colr#colr-table-and-opentype-font-variations/19`), or without a map the number itself. 0xFFFFFFFF as the first number says that nothing
varies, the numbers of the others do not begin again at 0 (`colr#colr-table-and-opentype-font-variations/20`), and without a store the field says
nothing (`colr#colr-table-and-opentype-font-variations/24`). A row that the store has not, such as 0xFFFF of the data 0xFFFF, has no delta.
[`colr#baseglyphlist-layerlist-and-cliplist/27`, `colr#color-references-colorstop-and-colorline/17`, `colr#colr-header/9,12-14`, `colr#colr-table-and-opentype-font-variations/8-18,21-23,25`,
`colr#formats-2-and-3-paintsolid-paintvarsolid/6`, `colr#formats-4-and-5-paintlineargradient-paintvarlineargradient/9`, `colr#formats-6-and-7-paintradialgradient-paintvarradialgradient/9`,
`colr#formats-8-and-9-paintsweepgradient-paintvarsweepgradient/9`, `colr#overview-2/2-5`] -/
def Source.delta (s : Source) (varIndexBase? : Option Nat) (k : Nat) : Read Rat := do
  let (some base, some store) := (varIndexBase?, s.store?) | return 0
  if base = 0xFFFFFFFF ∨ base + k > 0xFFFFFFFF then return 0
  let (outer, inner) ← match s.map? with
    | some map => map.get (base + k)
    | none => pure ((base + k) / 0x10000, (base + k) % 0x10000)
  store.delta outer inner s.instance_

/-- A value with its delta, which is an integer that is added to the integer that is stored, whatever that counts in.
[`colr#color-references-colorstop-and-colorline/18`, `colr#colr-table-and-opentype-font-variations/4-7,31-33`, `colr#formats-14-and-15-painttranslate-paintvartranslate/5`,
`colr#formats-16-to-23-paintscale-and-variant-scaling-formats/13,17`, `colr#formats-2-and-3-paintsolid-paintvarsolid/7`,
`colr#formats-24-to-27-paintrotate-paintvarrotate-paintrotatearoundcenter-paintvarrotatearoundcenter/9,13`,
`colr#formats-28-to-31-paintskew-paintvarskew-paintskewaroundcenter-paintvarskewaroundcenter/9,13`, `colr#formats-8-and-9-paintsweepgradient-paintvarsweepgradient/10`,
`otvarcommonformats#item-variation-store-header-and-item-variation-data-subtables/29-31,34,36,37`] -/
def Source.value (s : Source) (stored : Int) (unit : Rat) (varIndexBase? : Option Nat) (k : Nat) : Read Rat :=
  return (stored + (← s.delta varIndexBase? k)) * unit

/-- What one unit of a stored number is: of an `F2DOT14`, of a `Fixed`, and of a number of design units. -/
def ofF2Dot14 : Rat := 1 / 0x4000
def ofFixed : Rat := 1 / 0x10000
def ofUnits : Rat := 1

/-! ## Transforms (`colr#transformations`, `colr#transformations/34`) -/

/-- One transform around a point: that point goes to the origin, and back afterwards.
[`colr#formats-24-to-27-paintrotate-paintvarrotate-paintrotatearoundcenter-paintvarrotatearoundcenter/15`] -/
def around (center : Point) (t : Transform) : Transform :=
  (({ e := center.x, f := center.y } : Transform).after t).after { e := -center.x, f := -center.y }

/-- A turn against the clock (`colr#formats-24-to-27-paintrotate-paintvarrotate-paintrotatearoundcenter-paintvarrotatearoundcenter`): 1 is 180°.
[`colr#formats-24-to-27-paintrotate-paintvarrotate-paintrotatearoundcenter-paintvarrotatearoundcenter/3,4,6,16-20,24-26,29,30`,
`colr#formats-8-and-9-paintsweepgradient-paintvarsweepgradient/15`, `colr#transformations/29,34`] -/
def rotation (angle : Rat) : Transform := let (cos, sin) := cosSin angle; { a := cos, b := sin, c := -sin, d := cos }

/-- A skew by an angle in each direction
(`colr#formats-28-to-31-paintskew-paintvarskew-paintskewaroundcenter-paintvarskewaroundcenter`): `xy = -tan φ` and `yx = tan ψ`. The tangent of
a right angle does not exist, and nothing is painted.
[`colr#formats-28-to-31-paintskew-paintvarskew-paintskewaroundcenter-paintvarskewaroundcenter/1,3,4,6,15,16,18,19,23-25,28,29`] -/
def skew? (x y : Rat) : Option Transform :=
  let tan? (angle : Rat) : Option Rat := let (cos, sin) := cosSin angle; if cos = 0 then none else some (sin / cos)
  return { b := ← tan? y, c := -(← tan? x) }

/-- Where a point comes from, or nothing for a transform that makes everything a line or a point: then nothing is painted
(`colr#radial-gradients/50`). -/
def _root_.Raster.Transform.inverse? (t : Transform) : Option Transform :=
  let det := t.a * t.d - t.b * t.c
  if det = 0 then none
  else
    let (a, b, c, d) := (t.d / det, -t.b / det, -t.c / det, t.a / det)
    some { a, b, c, d, e := -(a * t.e + c * t.f), f := -(b * t.e + d * t.f) }

/-! ## The tree -/

/-- What is painted. `nothing` is a paint that is not well formed or whose format nobody knows: it counts as bounded
(`colr#color-glyphs-as-a-directed-acyclic-graph/37,40`).
[`colr#introduction-2d-graphic-concepts/27`, `colr#layering/14`] -/
inductive Painting where
  | nothing
  /-- Paints on top of each other, the first at the bottom. -/
  | layers (all : List Painting)
  | solid (color : Color)
  | linear (line : Line) (p₀ p₁ p₂ : Point)
  | radial (line : Line) (c₀ : Point) (r₀ : Rat) (c₁ : Point) (r₁ : Rat)
  | sweep (line : Line) (center : Point) (start stop : Rat)
  /-- What is inside of the outline of a glyph, which is given too, of what is below. -/
  | clip (glyph : Nat) (outline : Path) (inner : Painting)
  /-- What is below, moved. -/
  | moved (t : Transform) (inner : Painting)
  /-- What is inside of a box of another glyph, as left, bottom, right and top. -/
  | boxed (box : Rat × Rat × Rat × Rat) (inner : Painting)
  | composite (mode : Nat) (source backdrop : Painting)
deriving Inhabited

/-- The stops of a color line, or nothing where one of them names an entry that the palette has not: the paint is not well formed then, and it is ignored as the page says of
such a paint (`colr#color-glyphs-as-a-directed-acyclic-graph/37`), for the page does not say what such a color is (`docs/open-points.md`). -/
private def stopsOf (s : Source) (stops : List (Int × Nat × Int × Option Nat)) : Read (Option (List (Rat × Color))) := do
  let all ← stops.mapM fun (offset, index, alpha, base?) => do
    let some color := s.palette.color? index (← s.value alpha ofF2Dot14 base? 1) | return none
    return some (← s.value offset ofF2Dot14 base? 0, color)
  return all.mapM id

/-- A color line (`colr#color-references-colorstop-and-colorline`), and the same with values that vary.
[`colr#color-lines/7,54-57`, `colr#color-references-colorstop-and-colorline/16,21,22`, `colr#formats-4-and-5-paintlineargradient-paintvarlineargradient/6`,
`colr#formats-6-and-7-paintradialgradient-paintvarradialgradient/6`, `colr#formats-8-and-9-paintsweepgradient-paintvarsweepgradient/6`,
`otvarcommonformats#associating-target-items-to-variation-data/8,9`] -/
def Source.line (s : Source) (l : Link ColorLine) : Read (Option Line) := do
  let t ← l.get
  return (← stopsOf s ((← t.colorStops.toArray).toList.map fun c => (c.stopOffset, c.paletteIndex, c.alpha, none))).map ({ extend_ := t.extend_, stops := · })

/-- [`colr#color-lines/8,58`] -/
def Source.varLine (s : Source) (l : Link VarColorLine) : Read (Option Line) := do
  let t ← l.get
  return (← stopsOf s ((← t.colorStops.toArray).toList.map fun c => (c.stopOffset, c.paletteIndex, c.alpha, some c.varIndexBase))).map ({ extend_ := t.extend_, stops := · })

/-- A gradient, or nothing for a line that cannot be drawn (`colr#color-lines/43`, `colr#sweep-gradients/18`) or whose colors are not there.
[`colr#gradients/1,2`] -/
private def drawn (l? : Option Line) (p : Line → Painting) : Painting := match l? with
  | some l => if l.isWellFormed then p l else .nothing
  | none => .nothing

/-- The box that a glyph is cut to (`colr#baseglyphlist-layerlist-and-cliplist/20,22`): it can vary, and then its edges are rounded outwards.
[`colr#baseglyphlist-layerlist-and-cliplist/16-18,21,25,26`, `colr#colr-table-and-opentype-font-variations/27`, `colr#metrics-and-boundedness-of-color-glyphs-using-version-1-formats/16`] -/
def Source.clipBox? (s : Source) (list : ClipList) (glyph : Nat) : Read (Option (Rat × Rat × Rat × Rat)) := do
  let some r := (← list.clips.toArray).toList.find? fun r => r.startGlyphID ≤ glyph ∧ glyph ≤ r.endGlyphID | return none
  match ← r.clipBoxOffset.get? with
  | none => return none
  | some (.format1 b) => return some (b.xMin, b.yMin, b.xMax, b.yMax)
  | some (.format2 b) =>
    let base := some b.varIndexBase
    return some ((← s.value b.xMin ofUnits base 0).floor, (← s.value b.yMin ofUnits base 1).floor,
      (← s.value b.xMax ofUnits base 2).ceil, (← s.value b.yMax ofUnits base 3).ceil)

/-- The box of a glyph in the clip list, if it has one. -/
def Source.boxOf? (s : Source) (glyph : Nat) : Read (Option (Rat × Rat × Rat × Rat)) := match s.clips? with
  | some list => s.clipBox? list glyph
  | none => return none

/-- The paint with an offset in the table as a tree, with how many paints are left of `Source.mostPaints`. `path` has the offsets of the paints above it: one that is among
them would go around in a circle, and is nothing (`colr#color-glyphs-as-a-directed-acyclic-graph/28,32`). What is wrong with a paint makes that paint nothing, and the others are painted
all the same (`colr#color-glyphs-as-a-directed-acyclic-graph/37,38`); so does a format that nobody knows (`colr#color-glyphs-as-a-directed-acyclic-graph/40`). A limit of this library
counts for the whole glyph: `depth` (spec 064, Annex G) and the number of paints.
[`colr#color-glyphs-as-a-directed-acyclic-graph/1-4,6-11,24-27,30,33,34`, `colr#colors-and-solid-color-fills/10`, `colr#filling-shapes/1,2,4-6,10-12,15`,
`colr#format-1-paintcolrlayers/1-3,7`, `colr#format-10-paintglyph/1,2,6,7`, `colr#format-11-paintcolrglyph/1,4`, `colr#format-32-paintcomposite/1,2,8`,
`colr#formats-12-and-13-painttransform-paintvartransform/1,6-10,12,13,15`, `colr#formats-14-and-15-painttranslate-paintvartranslate/1,8,10,12`,
`colr#formats-16-to-23-paintscale-and-variant-scaling-formats/1,3,4,6,8,10,16,20`, `colr#formats-2-and-3-paintsolid-paintvarsolid/1`,
`colr#formats-24-to-27-paintrotate-paintvarrotate-paintrotatearoundcenter-paintvarrotatearoundcenter/12,21,28`,
`colr#formats-28-to-31-paintskew-paintvarskew-paintskewaroundcenter-paintvarskewaroundcenter/12,17,20,27`, `colr#formats-4-and-5-paintlineargradient-paintvarlineargradient/1`,
`colr#formats-6-and-7-paintradialgradient-paintvarradialgradient/1`, `colr#formats-8-and-9-paintsweepgradient-paintvarsweepgradient/1`, `colr#introduction-2d-graphic-concepts/20-26,28`,
`colr#layering/16-21,29-33,38,39,42`, `colr#linear-gradients/22`, `colr#overview/16,17`, `colr#overview-2/8`, `colr#paint-tables/1-3,5,6`, `colr#radial-gradients/73`,
`colr#re-use-by-referencing-shared-subtables/1-11`, `colr#re-use-using-paintcolrglyph/1-8`, `colr#re-use-using-paintcolrlayers/1-3,10-12`, `colr#sweep-gradients/42`,
`colr#transformations/4,13,14,16-18,20,21,23,24`] -/
def build (s : Source) : (depth : Nat) → (path : List Nat) → (place : Place) → (left : Nat) → Read (Painting × Nat)
  | 0, _, _, _ => .error (.limit "paints inside of each other")
  | depth + 1, path, place, left => do
    let left ← if left = 0 then .error (.limit "paints of a color glyph") else pure (left - 1)
    let b ← match place.bytes with
      | .ok b => pure b
      | .error _ => return (.nothing, left)
    -- where the paint is in the table, which says which one it is: each window runs to the end of the table
    let own := s.table.size - b.size
    if place.isNull || path.contains own then return (.nothing, left)
    let child (l : Place) (left : Nat) : Read (Painting × Nat) := build s depth (own :: path) l left
    let moved (l : Place) (t : Transform) : Read (Painting × Nat) := do let (p, left) ← child l left; return (.moved t p, left)
    let value := s.value
    let painted : Read (Painting × Nat) := do match ← Paint.read b with
      | .paintColrLayers t => do
        let some list := s.layers? | return (.nothing, left)
        let (all, left) ← (List.range t.numLayers).foldlM (init := ([], left)) fun (all, left) k => do
          let (p, left) ← child (← list.paintOffsets.get (t.firstLayerIndex + k)) left
          return (all ++ [p], left)
        return (.layers all, left)
      | .paintSolid t => return (((s.palette.color? t.paletteIndex (t.alpha * ofF2Dot14)).map .solid).getD .nothing, left)
      | .paintVarSolid t => do
        return (((s.palette.color? t.paletteIndex (← value t.alpha ofF2Dot14 (some t.varIndexBase) 0)).map .solid).getD .nothing, left)
      | .paintLinearGradient t => do
        return (drawn (← s.line t.colorLineOffset) (.linear · ⟨t.x0, t.y0⟩ ⟨t.x1, t.y1⟩ ⟨t.x2, t.y2⟩), left)
      | .paintVarLinearGradient t => do
        let v := fun (stored : Int) k => value stored ofUnits (some t.varIndexBase) k
        let (p₀, p₁, p₂) := (⟨← v t.x0 0, ← v t.y0 1⟩, ⟨← v t.x1 2, ← v t.y1 3⟩, ⟨← v t.x2 4, ← v t.y2 5⟩)
        return (drawn (← s.varLine t.colorLineOffset) (.linear · p₀ p₁ p₂), left)
      | .paintRadialGradient t => do
        return (drawn (← s.line t.colorLineOffset) (.radial · ⟨t.x0, t.y0⟩ t.radius0 ⟨t.x1, t.y1⟩ t.radius1), left)
      | .paintVarRadialGradient t => do
        let v := fun (stored : Int) k => value stored ofUnits (some t.varIndexBase) k
        let (c₀, r₀, c₁, r₁) := (⟨← v t.x0 0, ← v t.y0 1⟩, ← v t.radius0 2, ⟨← v t.x1 3, ← v t.y1 4⟩, ← v t.radius1 5)
        return (drawn (← s.varLine t.colorLineOffset) (.radial · c₀ r₀ c₁ r₁), left)
      | .paintSweepGradient t => do
        let (start, stop) := (sweepAngle (t.startAngle * ofF2Dot14), sweepAngle (t.endAngle * ofF2Dot14))
        return (drawn (← s.line t.colorLineOffset) (.sweep · ⟨t.centerX, t.centerY⟩ start stop), left)
      | .paintVarSweepGradient t => do
        let base := some t.varIndexBase
        let center : Point := ⟨← value t.centerX ofUnits base 0, ← value t.centerY ofUnits base 1⟩
        let (start, stop) := (sweepAngle (← value t.startAngle ofF2Dot14 base 2), sweepAngle (← value t.endAngle ofF2Dot14 base 3))
        return (drawn (← s.varLine t.colorLineOffset) (.sweep · center start stop), left)
      | .paintGlyph t => do
        -- only the outline of the glyph is used, whatever colors it has (`colr#format-10-paintglyph/4,5`); for a glyph that the font has not reading it is a fault
        let (inner, left) ← child t.paintOffset left
        return (.clip t.glyphID (← s.outline t.glyphID) inner, left)
      | .paintColrGlyph t => do
        -- the graph of another glyph (`colr#format-11-paintcolrglyph/3`), cut to the box of that glyph as HarfBuzz and skrifa do: the page says that nothing of a glyph
        -- is drawn outside of its box, and not whether that holds where it is in another one (`docs/open-points.md`)
        let some list := s.glyphs? | return (.nothing, left)
        let some r := (← list.baseGlyphPaintRecords.toArray).toList.find? (·.glyphID = t.glyphID) | return (.nothing, left)
        let (inner, left) ← child r.paintOffset left
        return ((match ← s.boxOf? t.glyphID with
          | some box => .boxed box inner
          | none => inner), left)
      | .paintTransform t => do
        let m ← t.transformOffset.get
        moved t.paintOffset ⟨m.xx * ofFixed, m.yx * ofFixed, m.xy * ofFixed, m.yy * ofFixed, m.dx * ofFixed, m.dy * ofFixed⟩
      | .paintVarTransform t => do
        let m ← t.transformOffset.get
        let v := fun (stored : Int) k => value stored ofFixed (some m.varIndexBase) k
        moved t.paintOffset ⟨← v m.xx 0, ← v m.yx 1, ← v m.xy 2, ← v m.yy 3, ← v m.dx 4, ← v m.dy 5⟩
      | .paintTranslate t => moved t.paintOffset { e := t.dx, f := t.dy }
      | .paintVarTranslate t => do
        let base := some t.varIndexBase
        moved t.paintOffset { e := ← value t.dx ofUnits base 0, f := ← value t.dy ofUnits base 1 }
      | .paintScale t => moved t.paintOffset { a := t.scaleX * ofF2Dot14, d := t.scaleY * ofF2Dot14 }
      | .paintVarScale t => do
        let base := some t.varIndexBase
        moved t.paintOffset { a := ← value t.scaleX ofF2Dot14 base 0, d := ← value t.scaleY ofF2Dot14 base 1 }
      | .paintScaleAroundCenter t => moved t.paintOffset (around ⟨t.centerX, t.centerY⟩ { a := t.scaleX * ofF2Dot14, d := t.scaleY * ofF2Dot14 })
      | .paintVarScaleAroundCenter t => do
        let base := some t.varIndexBase
        moved t.paintOffset (around ⟨← value t.centerX ofUnits base 2, ← value t.centerY ofUnits base 3⟩
          { a := ← value t.scaleX ofF2Dot14 base 0, d := ← value t.scaleY ofF2Dot14 base 1 })
      | .paintScaleUniform t => moved t.paintOffset { a := t.scale * ofF2Dot14, d := t.scale * ofF2Dot14 }
      | .paintVarScaleUniform t => do
        let scale ← value t.scale ofF2Dot14 (some t.varIndexBase) 0
        moved t.paintOffset { a := scale, d := scale }
      | .paintScaleUniformAroundCenter t => moved t.paintOffset (around ⟨t.centerX, t.centerY⟩ { a := t.scale * ofF2Dot14, d := t.scale * ofF2Dot14 })
      | .paintVarScaleUniformAroundCenter t => do
        let base := some t.varIndexBase
        let scale ← value t.scale ofF2Dot14 base 0
        moved t.paintOffset (around ⟨← value t.centerX ofUnits base 1, ← value t.centerY ofUnits base 2⟩ { a := scale, d := scale })
      | .paintRotate t => moved t.paintOffset (rotation (t.angle * ofF2Dot14))
      | .paintVarRotate t => do moved t.paintOffset (rotation (← value t.angle ofF2Dot14 (some t.varIndexBase) 0))
      | .paintRotateAroundCenter t => moved t.paintOffset (around ⟨t.centerX, t.centerY⟩ (rotation (t.angle * ofF2Dot14)))
      | .paintVarRotateAroundCenter t => do
        let base := some t.varIndexBase
        moved t.paintOffset (around ⟨← value t.centerX ofUnits base 1, ← value t.centerY ofUnits base 2⟩ (rotation (← value t.angle ofF2Dot14 base 0)))
      | .paintSkew t => do
        let some m := skew? (t.xSkewAngle * ofF2Dot14) (t.ySkewAngle * ofF2Dot14) | return (.nothing, left)
        moved t.paintOffset m
      | .paintVarSkew t => do
        let base := some t.varIndexBase
        let some m := skew? (← value t.xSkewAngle ofF2Dot14 base 0) (← value t.ySkewAngle ofF2Dot14 base 1) | return (.nothing, left)
        moved t.paintOffset m
      | .paintSkewAroundCenter t => do
        let some m := skew? (t.xSkewAngle * ofF2Dot14) (t.ySkewAngle * ofF2Dot14) | return (.nothing, left)
        moved t.paintOffset (around ⟨t.centerX, t.centerY⟩ m)
      | .paintVarSkewAroundCenter t => do
        let base := some t.varIndexBase
        let some m := skew? (← value t.xSkewAngle ofF2Dot14 base 0) (← value t.ySkewAngle ofF2Dot14 base 1) | return (.nothing, left)
        moved t.paintOffset (around ⟨← value t.centerX ofUnits base 2, ← value t.centerY ofUnits base 3⟩ m)
      | .paintComposite t => do
        let (source, left) ← child t.sourcePaintOffset left
        let (backdrop, left) ← child t.backdropPaintOffset left
        return (.composite t.compositeMode source backdrop, left)
    match painted with
    | .error (.limit which) => .error (.limit which)
    | .error _ => return (.nothing, left)
    | .ok done => return done

/-! ## Bounds (`colr#metrics-and-boundedness-of-color-glyphs-using-version-1-formats`) -/

/-- Whether something is painted only in a part of the plane that has an end
(`colr#metrics-and-boundedness-of-color-glyphs-using-version-1-formats/4`). For two paints together it depends on their mode
(`colr#format-32-paintcomposite`).
[`colr#format-32-paintcomposite/12,13,15-27`, `colr#metrics-and-boundedness-of-color-glyphs-using-version-1-formats/6,8-13`] -/
def Painting.isBounded : Painting → Bool
  | .nothing => true
  | .layers all => all.attach.all fun ⟨p, _⟩ => p.isBounded
  | .solid _ | .linear .. | .radial .. | .sweep .. => false
  | .clip .. | .boxed .. => true
  | .moved _ inner => inner.isBounded
  | .composite mode source backdrop =>
    if mode = CompositeMode.COMPOSITE_CLEAR then true
    else if mode = CompositeMode.COMPOSITE_SRC ∨ mode = CompositeMode.COMPOSITE_SRC_OUT then source.isBounded
    else if mode = CompositeMode.COMPOSITE_DEST ∨ mode = CompositeMode.COMPOSITE_DEST_OUT then backdrop.isBounded
    else if mode = CompositeMode.COMPOSITE_SRC_IN ∨ mode = CompositeMode.COMPOSITE_DEST_IN then source.isBounded || backdrop.isBounded
    -- a mode that nobody knows clears both
    else if mode > CompositeMode.COMPOSITE_HSL_LUMINOSITY then true
    else source.isBounded && backdrop.isBounded

/-! ## The color of a point (`colr#colr-version-1-rendering-algorithm`) -/

/-- Whether a point is inside of an outline, whose curves are halved `halvings` times: that decides it for every point that is not that near to a
curve (`Raster.Path.Inside`). -/
def contains (outline : Path) (halvings : Nat) (p : Point) : Bool := Raster.inside .nonzero (outline.flatten halvings) p

/-- The color of a point in design units, by the steps of the page (`colr#colr-version-1-rendering-algorithm/5`): layers one over the other,
an outline that keeps the rest away, a transform that says where the point comes from, and the two parts of a composition each by itself.
[`colr#colr-table-and-opentype-font-variations/2`, `colr#colr-version-1-rendering-algorithm/4,8-12`, `colr#compositing-and-blending/5-7,28,29`, `colr#format-32-paintcomposite/9`,
`colr#formats-12-and-13-painttransform-paintvartransform/16-18`, `colr#formats-14-and-15-painttranslate-paintvartranslate/13`,
`colr#formats-24-to-27-paintrotate-paintvarrotate-paintrotatearoundcenter-paintvarrotatearoundcenter/31`,
`colr#formats-28-to-31-paintskew-paintvarskew-paintskewaroundcenter-paintvarskewaroundcenter/30`, `colr#linear-gradients/21`, `colr#radial-gradients/50`, `colr#transformations/1-3,8,9,26,27`] -/
def Painting.color (halvings : Nat) : Painting → Point → Color
  | .nothing, _ => .clear
  | .layers all, p => all.attach.foldl (init := .clear) fun below ⟨paint, _⟩ => over (paint.color halvings p) below
  | .solid c, _ => c
  | .linear l p₀ p₁ p₂, p => ((linear? p₀ p₁ p₂ p).map l.color).getD .clear
  | .radial l c₀ r₀ c₁ r₁, p => ((radial? c₀ r₀ c₁ r₁ p).map l.color).getD .clear
  | .sweep l center start stop, p => l.swept center start stop p
  | .clip _ outline inner, p => if contains outline halvings p then inner.color halvings p else .clear
  | .moved t inner, p => match t.inverse? with
    | some back => inner.color halvings (back.apply p)
    | none => .clear
  | .boxed (xMin, yMin, xMax, yMax) inner, p => if xMin ≤ p.x && p.x ≤ xMax && yMin ≤ p.y && p.y ≤ yMax then inner.color halvings p else .clear
  | .composite mode source backdrop, p => Colr.composite mode (source.color halvings p) (backdrop.color halvings p)

/-! ## Glyphs -/

/-- A color glyph as a font has it: its paints, and the box that cuts them. `ColorGlyph.drawn` is what is painted of it. -/
structure ColorGlyph where
  painting : Painting
  box? : Option (Rat × Rat × Rat × Rat) := none
deriving Inhabited

/-- What is painted of a glyph: its paints in its box. Without a box, and with paints that are not bounded, it is nothing (`colr#metrics-and-boundedness-of-color-glyphs-using-version-1-formats/17,18`).
[`colr#baseglyphlist-layerlist-and-cliplist/22`, `colr#metrics-and-boundedness-of-color-glyphs-using-version-1-formats/5,15`] -/
def ColorGlyph.drawn (g : ColorGlyph) : Painting := match g.box? with
  | some box => .boxed box g.painting
  | none => if g.painting.isBounded then g.painting else .nothing

/-- spec 064 FR5: whatever a font says, what is painted of a glyph is bounded. -/
theorem ColorGlyph.isBounded_drawn (g : ColorGlyph) : g.drawn.isBounded = true := by
  unfold ColorGlyph.drawn
  split
  · simp [Painting.isBounded]
  · split
    · assumption
    · simp [Painting.isBounded]

/-- The color of a point of a glyph: nothing outside of its box. -/
def ColorGlyph.color (g : ColorGlyph) (halvings : Nat) (p : Point) : Color := g.drawn.color halvings p

/-- The colors of a glyph (`colr#mixing-version-0-and-version-1-formats/7,8`): the graph of version 1 if there is one, or else the layers of
version 0, each an outline with one color, the first at the bottom (`colr#baseglyph-and-layer-records`, `colr#layering`). Its advance and its vertical
origin are those of the glyph itself (`colr#metrics-and-boundedness-of-color-glyphs-using-version-1-formats/1-3`). `none` is a glyph without colors, which a client draws as its outline.
[`colr#baseglyph-and-layer-records/3,4,7-11`, `colr#baseglyphlist-layerlist-and-cliplist/1,5,6`, `colr#color-glyphs-as-a-directed-acyclic-graph/35`,
`colr#introduction-2d-graphic-concepts/7,8,11-13`, `colr#layering/2-7`, `colr#mixing-version-0-and-version-1-formats/1,2,4,6,9`, `colr#overview/2,3,12,13`] -/
def glyph? (s : Source) (h : Header) (glyph : Nat) (depth : Nat := 100) : Read (Option ColorGlyph) := do
  let one? ← match s.glyphs? with
    | some list => pure ((← list.baseGlyphPaintRecords.toArray).toList.find? (·.glyphID = glyph))
    | none => pure none
  match one? with
  | some r =>
    let (painting, _) ← build s depth [] r.paintOffset s.mostPaints
    return some { painting, box? := ← s.boxOf? glyph }
  | none =>
    if h.numBaseGlyphRecords = 0 then return none
    let some r := (← (← h.baseGlyphRecordsOffset.get).toArray).toList.find? (·.glyphID = glyph) | return none
    let layers ← h.layerRecordsOffset.get
    let all ← (List.range r.numLayers).mapM fun k => do
      let l ← layers.get (r.firstLayerIndex + k)
      -- a layer whose glyph or color the font has not is nothing, as a paint of version 1 is then (`docs/open-points.md`)
      let some color := s.palette.color? l.paletteIndex | return Painting.nothing
      if l.glyphID ≥ s.numGlyphs then return Painting.nothing
      return Painting.clip l.glyphID (← s.outline l.glyphID) (.solid color)
    return some { painting := .layers all }

/-- Rational numbers as they are, with y upwards as in the design grid, where the paints of `COLR` are too (`colr#transformations`). -/
def _root_.Fonts.Outline.upwards : Drawing Rat where
  middle a b := (a + b) / 2
  place x y := ⟨x, y⟩

/-- What `COLR` is read with at an instance, with one of the palettes of `CPAL`: without `CPAL` the table is ignored (`colr#overview`). A palette that the font has not is its first one, as
HarfBuzz and Skia take it; the page leaves the choice to a client (`colr#colors-and-solid-color-fills`, `docs/open-points.md`).
[`colr#colr-header/4,6-8,10`, `colr#overview/24,25`] -/
def source? (f : Font) (instance_ : Coordinates) (paletteIndex : Nat := 0) (foreground : Color := { alpha := 1 }) : Read (Option (Source × Header)) := do
  let some (table, h) ← f.known? (.of "COLR") Header.read | return none
  let some (_, c) ← f.known? (.of "CPAL") Cpal.Header.read | return none
  let entries := ((← c.palette? paletteIndex) <|> (← c.palette? 0)).getD #[]
  let find {α : Type} (l : Option (Link α)) : Read (Option α) := match l with
    | some l => l.get?
    | none => return none
  let store? ← match h.itemVariationStoreOffset with
    | some l => if l.isNull then pure none else some <$> ItemVariations.read (← table.drop l.offset) (← f.axisCount)
    | none => pure none
  return some ({ table, layers? := ← find h.layerListOffset, glyphs? := ← find h.baseGlyphListOffset, clips? := ← find h.clipListOffset, palette := { entries, foreground }, instance_
                 store?, map? := ← find h.varIndexMapOffset, numGlyphs := ← f.numGlyphs
                 outline := fun glyph => do (← f.outline instance_ glyph).pathBy Outline.upwards }, h)

end Fonts.Colr
