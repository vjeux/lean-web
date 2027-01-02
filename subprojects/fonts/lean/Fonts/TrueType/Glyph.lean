import Fonts.Gen.Glyph
import Fonts.Table.Head
import Fonts.Outline

/-!
# Glyph descriptions

`loca` says where the description of each glyph is in `glyf`. A description is a header, and then either contours
("Simple glyph description") or other glyphs to put together ("Composite glyph description").
-/

namespace Fonts

namespace TrueType

/-- A point as a simple glyph gives it, in font design units.
[`glyf#simple-glyph-description/9`, `ttch01#funits-and-the-em-square/1`] -/
structure GlyphPoint where
  x : Int
  y : Int
  onCurve : Bool
deriving Repr, DecidableEq, Inhabited

/-- "Simple glyph description".
[`glyf#table-organization/10`, `ttch01#outlines/2-4`] -/
structure SimpleGlyph where
  /-- For each contour the index of its last point. -/
  endPtsOfContours : Array Nat
  instructions : Bytes
  points : Array GlyphPoint
  /-- OVERLAP_SIMPLE on the first flag. -/
  overlap : Bool
deriving Inhabited

/-- What the standard says a simple glyph is made of. How long its last three arrays are, only reading them tells. -/
def SimpleGlyph.layouts : List Layout := [{ page := "glyf", caption := "Simple Glyph table", name := "Simple", rows :=
  [("uint16", "endPtsOfContours[numberOfContours]"), ("uint16", "instructionLength"),
   ("uint8", "instructions[instructionLength]"), ("uint8", "flags[variable]"),
   ("uint8 or int16", "xCoordinates[variable]"), ("uint8 or int16", "yCoordinates[variable]")] }]

/-- Where a component goes, by `argument1` and `argument2`.
[`glyf#composite-glyph-description/21`, `gvar#point-numbers-and-processing-for-composite-glyphs/14`] -/
inductive Placement where
  /-- ARGS_ARE_XY_VALUES: an offset vector. -/
  | offset (x y : Int)
  /-- A point of the parent and a point of the component that come to the same place. -/
  | points (parent child : Nat)
deriving Repr, DecidableEq, Inhabited

/-- One component of a composite glyph. The matrix is in units of 1/16384. -/
structure Component where
  flags : Nat
  glyph : Nat
  placement : Placement
  xscale : Int := 0x4000
  scale01 : Int := 0
  scale10 : Int := 0
  yscale : Int := 0x4000
deriving Repr, Inhabited

namespace Component

/-- What the standard says a component is made of. Its flags say of what type the arguments are, and what follows. -/
def layouts : List Layout := [{ page := "glyf", caption := "Component Glyph record", name := "Component", rows :=
  [("uint16", "flags"), ("uint16", "glyphIndex"), ("uint8, int8, uint16 or int16", "argument1"),
   ("uint8, int8, uint16 or int16", "argument2"), ("[transform data]", "")] }]

/-- Whether a component has a flag. -/
def has (c : Component) (mask : Nat) : Bool := Fonts.has c.flags mask

def roundXYToGrid (c : Component) : Bool := c.has ComponentFlag.ROUND_XY_TO_GRID
def hasTransform (c : Component) : Bool :=
  c.has ComponentFlag.WE_HAVE_A_SCALE || c.has ComponentFlag.WE_HAVE_AN_X_AND_Y_SCALE || c.has ComponentFlag.WE_HAVE_A_TWO_BY_TWO
def useMyMetrics (c : Component) : Bool := c.has ComponentFlag.USE_MY_METRICS
def overlapCompound (c : Component) : Bool := c.has ComponentFlag.OVERLAP_COMPOUND
def scaledComponentOffset (c : Component) : Bool := c.has ComponentFlag.SCALED_COMPONENT_OFFSET
def unscaledComponentOffset (c : Component) : Bool := c.has ComponentFlag.UNSCALED_COMPONENT_OFFSET

end Component

/-- "Composite glyph description".
[`glyf#composite-glyph-description/3`, `glyf#table-organization/11`, `ttch01#outlines/5`] -/
structure CompositeGlyph where
  components : Array Component
  instructions : Bytes
deriving Inhabited

/-- Where the font has each component, as the points of a glyph that is made of others (`gvar#point-numbers-and-processing-for-composite-glyphs`). One that is placed by points has no place of its own, and nobody asks for it.
[`gvar#point-numbers-and-processing-for-composite-glyphs/4`] -/
def CompositeGlyph.offsets (g : CompositeGlyph) : Array (Int × Int) := g.components.map fun c => match c.placement with
  | .offset x y => (x, y)
  | .points .. => default

/-- What a description says. -/
inductive GlyphShape where
  | simple (g : SimpleGlyph)
  | composite (g : CompositeGlyph)
deriving Inhabited

/-- The description of a glyph. A glyph can have none: a space, which has the same offset in `loca` as the glyph after it. -/
structure GlyphDescription where
  header : GlyphHeader
  shape : GlyphShape
  /-- How many bytes it takes. What is after them only fills up the place that `loca` gives it. -/
  size : Nat

/-! ## Simple glyphs -/

/-- The flags of `n` points from an offset, and the offset after them. A flag can stand for up to 256 points.
[`glyf#simple-glyph-description/11,14-16`, `glyf/Simple Glyph flags/10-12`, `glyf/Simple Glyph table/5,6`] -/
def readFlags (b : Bytes) (n : Nat) (offset : Nat) : Read (Array Nat × Nat) := do
  let (flags, offset) ← go n #[] offset
  if flags.size = n then return (flags, offset) else throw "flags for more points than there are"
where
  -- each step has a flag for one point at least, so there are `n` after `n` steps
  go : Nat → Array Nat → Nat → Read (Array Nat × Nat)
    | 0, flags, offset => .ok (flags, offset)
    | fuel + 1, flags, offset =>
      if flags.size ≥ n then .ok (flags, offset)
      else do
        let flag ← b.u8 offset
        if has flag PointFlag.REPEAT_FLAG then
          let more ← b.u8 (offset + 1)
          go fuel (more.repeat (·.push flag) (flags.push flag)) (offset + 2)
        else go fuel (flags.push flag) (offset + 1)

/-- One coordinate of every point, from the flags: `short` says that it has one byte, `same` that it is the one before
it, or that the byte is positive.
[`glyf#simple-glyph-description/7,8`, `glyf/Simple Glyph flags/2-4,6-8,14-16,18-20`, `glyf/Simple Glyph table/7-10`] -/
def readCoordinates (b : Bytes) (flags : Array Nat) (short same : Nat) (offset : Nat) : Read (Array Int × Nat) := do
  let mut coordinates := Array.emptyWithCapacity flags.size
  let mut value : Int := 0
  let mut offset := offset
  for flag in flags do
    if has flag short then
      let d ← b.u8 offset
      value := if has flag same then value + d else value - d
      offset := offset + 1
    else if !has flag same then
      value := value + (← b.i16 offset)
      offset := offset + 2
    coordinates := coordinates.push value
  return (coordinates, offset)

/-- The simple glyph with a number of contours, from the offset after its header, and the offset after it.
[`glyf#simple-glyph-description/4,5,12,13`, `glyf/Simple Glyph flags/1`, `glyf/Simple Glyph table/1-4`] -/
def readSimpleGlyph (b : Bytes) (numberOfContours offset : Nat) : Read (SimpleGlyph × Nat) := do
  let ends ← (← Elems.of uint16 b offset numberOfContours).toArray
  let mut numPoints := 0
  for last in ends do
    if last < numPoints then throw "a contour ends before it begins"
    numPoints := last + 1
  let offset := offset + 2 * numberOfContours
  let instructionLength ← b.u16 offset
  let instructions ← b.sub (offset + 2) instructionLength
  let (flags, offset) ← readFlags b numPoints (offset + 2 + instructionLength)
  let (xs, offset) ← readCoordinates b flags PointFlag.X_SHORT_VECTOR PointFlag.X_IS_SAME_OR_POSITIVE_X_SHORT_VECTOR offset
  let (ys, offset) ← readCoordinates b flags PointFlag.Y_SHORT_VECTOR PointFlag.Y_IS_SAME_OR_POSITIVE_Y_SHORT_VECTOR offset
  let mut points := Array.emptyWithCapacity numPoints
  for flag in flags, x in xs, y in ys do
    points := points.push { x, y, onCurve := has flag PointFlag.ON_CURVE_POINT }
  return ({ endPtsOfContours := ends, instructions, points, overlap := flags[0]?.any (has · PointFlag.OVERLAP_SIMPLE) }, offset)

/-! ## Composite glyphs -/

/-- One component from an offset, and the offset after it.
[`glyf#composite-glyph-description/30-32,34,37,51,55,56,62,63`, `glyf/Component Glyph flags/1,2,5,6,8,9`, `glyf/Component Glyph record/1,2`,
`gvar#point-numbers-and-processing-for-composite-glyphs/15,18`] -/
def readComponent (b : Bytes) (offset : Nat) : Read (Component × Nat) := do
  let flags ← b.u16 offset
  let glyph ← b.u16 (offset + 2)
  let offset := offset + 4
  let words := has flags ComponentFlag.ARG_1_AND_2_ARE_WORDS
  let placement ←
    if has flags ComponentFlag.ARGS_ARE_XY_VALUES then
      if words then pure (Placement.offset (← b.i16 offset) (← b.i16 (offset + 2)))
      else pure (Placement.offset (← b.i8 offset) (← b.i8 (offset + 1)))
    else if words then pure (Placement.points (← b.u16 offset) (← b.u16 (offset + 2)))
    else pure (Placement.points (← b.u8 offset) (← b.u8 (offset + 1)))
  let offset := offset + if words then 4 else 2
  let c : Component := { flags, glyph, placement }
  if has flags ComponentFlag.WE_HAVE_A_SCALE then
    let scale ← b.i16 offset
    return ({ c with xscale := scale, yscale := scale }, offset + 2)
  else if has flags ComponentFlag.WE_HAVE_AN_X_AND_Y_SCALE then
    return ({ c with xscale := ← b.i16 offset, yscale := ← b.i16 (offset + 2) }, offset + 4)
  else if has flags ComponentFlag.WE_HAVE_A_TWO_BY_TWO then
    return ({ c with
      xscale := ← b.i16 offset, scale01 := ← b.i16 (offset + 2)
      scale10 := ← b.i16 (offset + 4), yscale := ← b.i16 (offset + 6) }, offset + 8)
  else return (c, offset)

/-- The components from an offset, as long as MORE_COMPONENTS is set, and the offset after them. A component takes 6
bytes or more, so what comes after `b.size` of them is beyond the end.
[`glyf#composite-glyph-description/15,16`, `glyf/Component Glyph flags/7`] -/
def readComponents (b : Bytes) (offset : Nat) : Read (Array Component × Nat) := go b.size #[] offset
where
  go : Nat → Array Component → Nat → Read (Array Component × Nat)
    | 0, _, _ => Bytes.beyond
    | fuel + 1, components, offset => do
      let (c, offset) ← readComponent b offset
      if c.has ComponentFlag.MORE_COMPONENTS then go fuel (components.push c) offset else return (components.push c, offset)

/-- The components from an offset, and the instructions after them, if the last component says that there are any (WE_HAVE_INSTRUCTIONS).
The prose says that they follow the last one when any of them has the flag; the pseudo-code tests the flags of the last one, as is done
here. With them comes the offset after them.
[`glyf#composite-glyph-description/64,65`, `glyf/Component Glyph flags/10`] -/
def readCompositeGlyph (b : Bytes) (offset : Nat) : Read (CompositeGlyph × Nat) := do
  let (components, offset) ← readComponents b offset
  if components.back?.any (·.has ComponentFlag.WE_HAVE_INSTRUCTIONS) then
    let length ← b.u16 offset
    return ({ components, instructions := ← b.sub (offset + 2) length }, offset + 2 + length)
  else return ({ components, instructions := .empty }, offset)

/-- The glyph that some bytes describe; none for no bytes.
[`glyf#composite-glyph-description/1`, `glyf#simple-glyph-description/1,3`, `glyf#table-organization/12`] -/
def readGlyph (b : Bytes) : Read (Option GlyphDescription) := do
  if b.size = 0 then return none
  let (header, offset) ← GlyphHeader.readThen b
  if header.numberOfContours ≥ 0 then
    if header.numberOfContours = 0 ∧ b.size ≤ offset + 1 then
      -- a glyph without contours can end after its header (`glyf#simple-glyph-description/2`)
      return some { header, shape := .simple { (default : SimpleGlyph) with endPtsOfContours := #[] }, size := offset }
    let (g, size) ← readSimpleGlyph b header.numberOfContours.toNat offset
    return some { header, shape := .simple g, size }
  else
    let (g, size) ← readCompositeGlyph b offset
    return some { header, shape := .composite g, size }

/-! ## The tables -/

/-- `glyf` and what is needed to read it. -/
structure Glyphs where
  glyf : Bytes
  numGlyphs : Nat
  long : Bool
  offsets : Elems Nat
deriving Inhabited

/-- Where the description of a glyph is in `glyf`.
[`glyf#table-organization/2,4,5,7,8`, `loca#/1,2,4-6,9,10`] -/
def Glyphs.location (g : Glyphs) (glyph : Nat) : Read (Nat × Nat) := do
  let first ← g.offsets.get glyph
  let last ← g.offsets.get (glyph + 1)
  if last < first then throw "the locations of glyphs are not in order"
  return if g.long then (first, last - first) else (2 * first, 2 * (last - first))

/-- The bytes of a glyph's description. -/
def Glyphs.bytes (g : Glyphs) (glyph : Nat) : Read Bytes := do
  let (offset, size) ← g.location glyph
  g.glyf.sub offset size

/-- The description of a glyph.
[`glyf#table-organization/1`] -/
def Glyphs.get (g : Glyphs) (glyph : Nat) : Read (Option GlyphDescription) := do
  readGlyph (← g.bytes glyph)

end TrueType

/-- The TrueType outlines of a font, if it has any.
[`head/table/27`, `loca#/12`] -/
def Font.glyphs? (f : Font) : Read (Option TrueType.Glyphs) := do
  let some glyf ← f.table? (.of "glyf") | return none
  let loca ← f.table (.of "loca")
  let numGlyphs ← f.numGlyphs
  match (← f.head).indexToLocFormat with
  | 0 => return some ⟨glyf, numGlyphs, false, (← LocaShort.read numGlyphs loca).offsets⟩
  | 1 => return some ⟨glyf, numGlyphs, true, (← LocaLong.read numGlyphs loca).offsets⟩
  | _ => throw "an unknown format of loca"

end Fonts
