import Fonts.Cff.Charstring
import Fonts.Gen.Bitmap
import Fonts.Path
import Fonts.TrueType.Exact
import Fonts.Variations.Space

/-!
# The outline of a glyph

What a font says a glyph is, for fonts with TrueType outlines and with CFF outlines alike: closed contours on rational
numbers, in units of the font, y upwards, and the glyph's origin at (0, 0). No engine's roundings are in it.
-/

namespace Fonts

/-- An instance of a font: a normalized coordinate for each axis, in 1/16384. None of them is the default. -/
abbrev Coordinates := Array Int

/-- The instance for some values of axes, each in 1/65536; an axis without a value has its default. A font that is not
variable has only the default.
[`fvar#variation-instance-selection/1,3`, `fvar#variationaxisrecord/15-17`, `otvarcommonformats#overview/4`, `otvaroverview#introduction/43-46`, `otvaroverview#terminology/20`,
`otvaroverview#variation-space-default-instances-and-adjustment-deltas/12,13,15`] -/
def Font.instance (f : Font) (values : List (Tag × Int)) : Read Coordinates := do
  match ← f.variationSpace? with
  | none => return #[]
  | some space => normalize space (← f.avar?) values

/-- Where the outlines of a font are, at an instance. -/
inductive Outlines where
  | trueType (s : TrueType.Source)
  | cff (t : Cff.Table) (unitsPerEm : Nat)
  /-- A font of bitmaps or drawings only: every glyph is empty. -/
  | none (numGlyphs : Nat)

/-- The tables that say what a glyph is and that are not read yet. OpenType 1.9.1 has neither. They are in the proposals of
HarfBuzz's authors for the next Open Font Format (github.com/harfbuzz/boring-expansion-spec), each in a page of its own. -/
def notYet : List (String × String) := [("GLYF", "beyond-64k.md"), ("VARC", "VARC.md")]

/-- Whether a font has `CFF ` or `CFF2`. -/
def Font.hasCff (f : Font) : Read Bool := do
  if (← f.known? (.of "CFF2") Cff2Header.read).isSome then return true
  return (← f.known? (.of "CFF ") Cff.Table.headerSize).isSome

/-- Whether a font has bitmaps or drawings of its glyphs. -/
def Font.hasImages (f : Font) : Read Bool := do
  if (← f.known? (.of "CBDT") Bitmap.CbdtHeader.read).isSome then return true
  if (← f.known? (.of "EBDT") Bitmap.EbdtHeader.read).isSome then return true
  return ["sbix", "SVG "].any fun tag => f.tables.any (·.tableTag = .of tag)

/-- Where engines have the top and the bottom of every glyph in a font without vertical metrics: at the typographic ascender and descender of `OS/2`. FreeType has those of the instance, and takes `hhea` for a
font without `OS/2`. -/
def Font.lineOfEngine (f : Font) (instance_ : Coordinates) (rounding : Rounding) : Read (Int × Int) := do
  let isFreeType : Bool := rounding = .freeType
  let typo? := (f.os2?).toOption.join.bind (·.typo?)
  let moves? : Option ValueVariations := if isFreeType then (f.mvar?).toOption.join else none
  -- a field of 16 bits, and a whole number that is added to it
  let moved (tag : String) (value : Int) : Read Int := match moves? with
    | some v => return wrap16 (value + ((← v.delta (.of tag) instance_ mostBits rounding) + 1 / 2).floor)
    | none => return value
  let (top, bottom) ← match typo? with
    | some t => pure (← moved "hasc" t.sTypoAscender, ← moved "hdsc" t.sTypoDescender)
    | none => if isFreeType then let h ← f.hhea; pure (h.ascender, h.descender) else pure (0, 0)
  return (top, if isFreeType then top - (top - bottom).natAbs else bottom)

/-- The outlines of a font at an instance. A font can have several kinds; its version says which one counts: 'OTTO' is that of fonts with
`CFF ` or `CFF2` (`otff#table-directory/7`), and one that has only the other kind is read, too. `mostBits` is how long its numbers can be,
and `rounding` whose numbers they are.
[`cff2#gvar-table/1`] -/
def Font.outlines (f : Font) (instance_ : Coordinates := #[]) (mostBits : Nat := Fonts.mostBits) (rounding : Rounding := .exact) : Read Outlines := do
  if let some (tag, page) := notYet.find? fun (tag, _) => f.tables.any (·.tableTag = .of tag) then
    unsupported s!"the table {tag} (boring-expansion-spec, {page})"
  let isCff ← if f.sfntVersion = (Tag.of "OTTO").code then f.hasCff else pure false
  unless isCff do
    if let some glyphs ← f.glyphs? then
      -- a table that cannot be read is one that the font has not, for these engines
      let more? (table : Read (Option MetricsVariations)) : Option (Nat → Read Rat) := do
        if rounding = .exact then none
        let v ← table.toOption.join
        return fun glyph => do
          let (outer, inner) ← v.advanceRow glyph
          v.store.delta outer inner instance_ (rounding := rounding)
      return .trueType {
        glyphs, horizontal := ← f.horizontalMetrics, vertical? := ← if rounding = .skrifa then pure none else f.verticalMetrics?
        variations? := ← f.glyphVariations?, instance_, mostBits, rounding, more? := (more? f.hvar?, more? f.vvar?)
        line := ← if rounding = .exact then pure (0, 0) else f.lineOfEngine instance_ rounding }
  match ← f.cff? instance_ mostBits with
  | some table => return .cff { table with rounding } (← f.head).unitsPerEm
  | none =>
    if ← f.hasImages then return .none (← f.numGlyphs)
    else throw "a font without outlines and bitmaps"

/-- What an outline depends on beside the font, the instance and the glyph. -/
structure OutlineOptions where
  /-- The size, in pixels per em across and up. A flex of a charstring is a line where it is less deep than a part of a pixel
  that the font says; without a size every flex is two curves. -/
  size? : Option (Rat × Rat) := none
  /-- Whether a flex is two curves at every size, as it is in every engine (`docs/disagreements.md`). -/
  isCurved : Bool := false
  /-- The numbers that the operator `random` of charstrings gives, one after the other: the font leaves them to whoever draws
  it. Without them they are pseudo-random, and the same each time. -/
  random? : Option (Nat → Cff.Fraction) := none
  /-- Limits, for fonts that ask for more than anybody waits for (spec 064, Annex G). First, how many operators and numbers a
  charstring can have, with those of its subroutines, and how many bytes its masks: the standard has no such limit. -/
  mostOperators : Nat := Fonts.mostOperators
  /-- How much work a TrueType glyph can be (`Source.glyph` says what counts). -/
  mostWork : Nat := Fonts.mostWork
  /-- How many glyphs can be inside of each other. The standard asks for no number (`glyf#composite-glyph-description/10`). -/
  mostNesting : Nat := Fonts.mostNesting
  /-- How many bits a number can have, its numerator and its denominator together. -/
  mostBits : Nat := Fonts.mostBits
  /-- Whose numbers the outline has. -/
  rounding : Rounding := .exact

/-- The outline of a glyph. Nothing here fits it to a grid: neither its instructions nor ROUND_XY_TO_GRID do anything. -/
def Outlines.get (o : Outlines) (glyph : Nat) (options : OutlineOptions := {}) : Read (Outline Rat) := do
  match o with
  | .trueType s =>
    let (g, _) ← s.glyph options.mostNesting [] glyph options.mostWork
    let origin := g.phantoms[0]!.1
    return g.outline.map fun x y => (x - origin, y)
  | .cff t unitsPerEm => Cff.exactOutline t unitsPerEm glyph options.mostOperators (if options.isCurved ∨ t.rounding ≠ .exact then Option.none else options.size?) options.random? options.mostBits
  | .none numGlyphs => if glyph < numGlyphs then return {} else throw "no glyph with this number"

/-- The outline of a glyph at an instance. -/
def Font.outline (f : Font) (instance_ : Coordinates) (glyph : Nat) (options : OutlineOptions := {}) : Read (Outline Rat) := do
  (← f.outlines instance_ options.mostBits options.rounding).get glyph options

/-! ## The path -/

/-- How a glyph is painted: only `CFF ` can say something else than that its outline is filled. -/
def Outlines.painting (o : Outlines) (glyph : Nat) : Read Cff.Table.Painting := match o with
  | .cff t _ => t.painting glyph
  | _ => .ok .filled

/-- The path of a glyph at a size in pixels per em: in pixels, x to the right and y down, with the glyph's origin at (0, 0). The nonzero
rule says what is inside of it, for every kind of outline (`docs/open-points.md` says why). Every size is taken: 0 draws all of a glyph in
one point, and a size below 0 turns it over. There is none for a glyph whose outline is stroked: `Font.outline` has that, and `Outlines.painting` how wide the line is.
[`cff2#paths/27,29,30,32-35`, `glyphformatcomparison#other-cff2-versus-cff-differences/9`, `ttch01#outlines/15`] -/
def Font.path (f : Font) (instance_ : Coordinates) (glyph : Nat) (pixelsPerEm : Rat) (options : OutlineOptions := {}) : Read Raster.Path := do
  let options := { options with size? := some (options.size?.getD (pixelsPerEm, pixelsPerEm)) }
  let outlines ← f.outlines instance_ options.mostBits options.rounding
  let .filled ← outlines.painting glyph | unsupported "a path to fill for a glyph that is stroked (Adobe #5176, Table 9, PaintType)"
  let path ← (← outlines.get glyph options).path
  let scale := pixelsPerEm / (← f.head).unitsPerEm
  return path.transform { a := scale, d := scale }

end Fonts
