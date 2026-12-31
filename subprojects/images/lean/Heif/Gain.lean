import Heif.Image
import Heif.Property
import Raster.CodePoints

/-!
# Gain maps (ISO 21496-1)

A picture that is stored for one display can come with a second one that says for each place how much more light, or less, there would be on another display: the first is the baseline image, the second the gain map, and
the alternate image is what comes out when the map is applied in whole. Between the two displays a part of it is applied, by how much light the display has above that of white (its headroom).

`Gain.Numbers.read` is the metadata, `Gain.Numbers.weight` how much of the map counts, and `Gain.at_` and `Gain.Channel.apply` are the formulas for one place. Which item is which is said by ISO/IEC 23008-12
(6.6.2.4 of its first amendment), and `Heif.Item.applied?` makes the picture.
-/

namespace Heif.Gain

open Raster Raster.Real Raster.Sdl Heif.Gen.Iso21496_1

/-- What is said of one component of the map (5.2.5): the least and the greatest logarithm to the base 2, the power by which its values are stored, and what is added to the two images before they are compared. -/
structure Channel where
  min : Rat
  max : Rat
  gamma : Rat
  baseOffset : Rat
  alternateOffset : Rat
deriving Repr, DecidableEq, Inhabited

/-- The metadata of a map (5.2 and 5.3.4). -/
structure Numbers where
  /-- Whether the map is applied to light of the primaries of the baseline image, and not to that of the alternate one. -/
  isInBase : Bool
  /-- The headroom of the two images: the logarithm to the base 2 of how much brighter than white they can be. -/
  baseHeadroom : Rat
  alternateHeadroom : Rat
  /-- For red, green and blue: the same three times when there is one for all of them (5.2.5.1). -/
  channels : Channel × Channel × Channel
deriving Repr, DecidableEq, Inhabited

/-- Why a map does not count. The baseline image is shown then (C.2.3; 4.1, note). -/
inductive Refused where
  /-- A later edition is needed to understand it. -/
  | unknown
  /-- Its numbers are none that the text allows. -/
  | wrong
  /-- Its fields are not all there. -/
  | short
deriving Repr, DecidableEq, Inhabited

/-- A fraction; none with a denominator of 0 (C.2.3). -/
def ratio? (n : Int) (d : Nat) : Option Rat := if d = 0 then none else some ((n : Rat) / d)

/-- One component's numbers (C.2.2, C.2.3): the greatest value is not below the least one (5.2.5.3), and the power is above 0 (5.2.5.6). -/
def Channel.of? (own : Fields) : Option Channel := do
  let min ← ratio? (own.get GainMapChannel.gain_map_min_numerator) (own.get GainMapChannel.gain_map_min_denominator)
  let max ← ratio? (own.get GainMapChannel.gain_map_max_numerator) (own.get GainMapChannel.gain_map_max_denominator)
  let gamma ← ratio? (own.get GainMapChannel.gamma_numerator : Nat) (own.get GainMapChannel.gamma_denominator)
  guard (min ≤ max && 0 < gamma)
  return { min, max, gamma
           baseOffset := ← ratio? (own.get GainMapChannel.base_offset_numerator) (own.get GainMapChannel.base_offset_denominator)
           alternateOffset := ← ratio? (own.get GainMapChannel.alternate_offset_numerator) (own.get GainMapChannel.alternate_offset_denominator) }

namespace Numbers

/-- The metadata that begin at a place, big-endian (C.2.1). What stands behind the last field that is known is not looked at. -/
def read (data : ByteArray) (start : Nat) : Except Refused Numbers := do
  let some own := GainMapMetadata.read language data start data.size | throw .short
  if (own.get GainMapMetadata.version).fields.get GainMapVersion.minimum_version != 0 then throw .unknown
  let numbers : Option Numbers := do
    let baseHeadroom ← ratio? (own.get GainMapMetadata.base_hdr_headroom_numerator : Nat) (own.get GainMapMetadata.base_hdr_headroom_denominator)
    let alternateHeadroom ← ratio? (own.get GainMapMetadata.alternate_hdr_headroom_numerator : Nat) (own.get GainMapMetadata.alternate_hdr_headroom_denominator)
    -- The two shall differ (5.2.7): else nothing says for which display the map is.
    guard (baseHeadroom ≠ alternateHeadroom)
    let channels ← match ← (own.get GainMapMetadata.channels).mapM (fun (one : Value) => Channel.of? one.fields) with
      | [one] => some (one, one, one)
      | [red, green, blue] => some (red, green, blue)
      | _ => none
    return { isInBase := own.get GainMapMetadata.use_base_colour_space = 1, baseHeadroom, alternateHeadroom, channels }
  match numbers with
    | some out => return out
    | none => throw .wrong

/-- How much of the map counts on a display with some headroom (6.3, formula 3): nothing at the headroom of the baseline image, and all of it from that of the alternate one on. It is below 0 when the baseline
image is the brighter one, for the map says by how much the brighter image exceeds the other (A.2, formula A.1). -/
def weight (own : Numbers) (headroom : Rat) : Rat :=
  let all := own.alternateHeadroom - own.baseHeadroom
  (if all < 0 then -1 else 1) * max 0 (min 1 ((headroom - own.baseHeadroom) / all))

/-- The weight of a map that counts in whole. -/
def fullWeight (own : Numbers) : Rat := own.weight own.alternateHeadroom

/-- spec 066 FR13: at the headroom of the baseline image the map counts for nothing, and at that of the alternate image for all of it. -/
theorem weight_ends (own : Numbers) (h : own.baseHeadroom ≠ own.alternateHeadroom) :
    own.weight own.baseHeadroom = 0 ∧ own.fullWeight = if own.alternateHeadroom - own.baseHeadroom < 0 then -1 else 1 := by
  have other : own.alternateHeadroom - own.baseHeadroom ≠ 0 := fun e => h (by grind)
  have none_ : own.baseHeadroom - own.baseHeadroom = 0 := by grind
  constructor
  · simp only [weight, none_, Rat.div_def, Rat.zero_mul]
    split <;> decide +kernel
  · simp only [fullWeight, weight, Rat.div_def, Rat.mul_inv_cancel _ other]
    split <;> decide +kernel

end Numbers

namespace Channel

/-- The logarithm to the base 2 for a stored value from 0 to 1 (6.2.1, formula 1). -/
def unnormalized (own : Channel) (p : Nat) (value : Rat) : Option Interval := do
  return ((ofRat p (own.max - own.min)).mul (← Coded.power p (ofRat p value) (1 / own.gamma))).add (ofRat p own.min)

/-- The light of the alternate image for that of the baseline one, where the map says `gain`, with so much of it (6.3, formula 2). -/
def apply (own : Channel) (p : Nat) (weight : Rat) (gain base : Interval) : Option Interval := do
  return (((base.add (ofRat p own.baseOffset)).mul (← (gain.mul (ofRat p weight)).exp2 p)).sub (ofRat p own.alternateOffset)).round (p + 32)

end Channel

/-- A map worked out: a logarithm for each of its samples and each color. -/
structure Table where
  width : Nat
  height : Nat
  gains : Array Light
deriving Inhabited

/-- The values of a map's samples, each from 0 to 1 (ISO/IEC 23008-12, 6.6.2.4.1): by its matrix and its range, with what comes out beyond them cut off. A map with one channel says the same for all three colors. None for a matrix
that nothing here knows. -/
def value? (map : Image) (colors : Nclx) (x y : Nat) : Option (Rat × Rat × Rat) := do
  let one (p : Nat) : Nat := (map.sample p x y).toNat
  let cut (v : Rat) : Rat := max 0 (min 1 v)
  if map.isMonochrome then
    let v := cut (Luma.unscaled map.bitDepth colors.isFull (one 0))
    return (v, v, v)
  let (r, g, b) ← Luma.color? colors.matrix (Luma.weights? colors.matrix (Primaries.ofCode? colors.primaries)) map.bitDepth colors.isFull (one 0) (one 1) (one 2)
  return (cut r, cut g, cut b)

def Table.of? (map : Image) (colors : Nclx) (channels : Channel × Channel × Channel) (p : Nat) : Option Table := do
  let (red, green, blue) := channels
  let gains ← (Array.range (map.width * map.height)).mapM fun i => do
    let (r, g, b) ← value? map colors (i % map.width) (i / map.width)
    let first ← red.unnormalized p r
    -- A map in gray has one number for all.
    if r = g && g = b && red = green && green = blue then return (first, first, first)
    return (first, ← green.unnormalized p g, ← blue.unnormalized p b)
  return { width := map.width, height := map.height, gains }

/-- Between which two samples a pixel is, and how far from the first of them. The first sample is where the first pixel is, as 6.2.2 prefers it. -/
def between (pixel pixels samples : Nat) : Nat × Nat × Rat :=
  let at_ := pixel * samples / pixels
  (min at_ (samples - 1), min (at_ + 1) (samples - 1), ((pixel * samples % pixels : Nat) : Rat) / pixels)

/-- What the map says for a pixel of an image of this size (6.2.2): where the two have other sizes it is between the four samples around the pixel, each by how near it is. The text leaves it open how a map is made larger. -/
def Table.at_ (own : Table) (p : Nat) (width height x y : Nat) : Light :=
  let get (x y : Nat) : Light := own.gains.getD (y * own.width + x) default
  let (left, right, across) := between x width own.width
  let (top, bottom, down) := between y height own.height
  let mix (t : Rat) (a b : Interval) : Interval := if t = 0 then a else (((ofRat p (1 - t)).mul a).add ((ofRat p t).mul b)).round (p + 32)
  let mixed (t : Rat) (a b : Light) : Light := (mix t a.1 b.1, mix t a.2.1 b.2.1, mix t a.2.2 b.2.2)
  mixed down (mixed across (get left top) (get right top)) (mixed across (get left bottom) (get right bottom))

end Gain

/-- A gain map with what is said of it, for an image that has its baseline's samples. -/
structure Gain where
  numbers : Gain.Numbers
  /-- The map, and what its samples mean. -/
  map : Image
  mapColors : Nclx
  /-- The colors of the alternate image, and how many bits its samples are meant to have (ISO/IEC 23008-12, 6.6.2.4.1). -/
  colors : Nclx
  profile : Option ByteArray := none
  bits : Nat := 8
  light : Option (Nat × Nat) := none
  /-- How large the image was to which the map belongs, and how it lies since then: the map lies as it was coded. -/
  size : Nat × Nat
  laid : Laid
deriving Inhabited

end Heif
