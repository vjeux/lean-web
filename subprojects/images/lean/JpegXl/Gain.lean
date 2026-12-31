import Heif.Gain
import JpegXl.Container
import JpegXl.Decode

/-!
# Gain maps in files of JPEG XL (ISO/IEC 18181-2, 9.11, with ISO 21496-1)

A file can have a second one in it, whose picture says how much more light, or less, each place would have on another display. What the metadata mean is said by
`Heif.Gain`; here is the box, and the arithmetic in the numbers that the samples of this decoder have.
-/

namespace JpegXl

/-- What the box `jhgm` has (Table 11). -/
structure GainBox where
  numbers : Heif.Gain.Numbers
  /-- The colors of the alternate image, where they aren't those of the baseline one. -/
  colors? : Option Colors := none
  icc? : Option ByteArray := none
  /-- A whole file. -/
  map : ByteArray
deriving Inhabited

/-- Reads the box. Its version is 0, and the profile is there exactly where the colors say so (9.11). None where the metadata don't count: the baseline image is shown then. -/
def GainBox.read (data : ByteArray) (most : Nat := 2 ^ 22) : Except Stop (Option GainBox) := do
  let wrong {α : Type} : Except Stop α := .error (.wrong "9.11")
  if data.size < 3 then throw .short
  if data[0]?.getD 0 ≠ 0 then return none
  let size := bigEndian data 1 2
  let i := 3 + size
  if data.size < i + 1 then throw .short
  let colorSize := bigEndian data i 1
  let j := i + 1 + colorSize
  if data.size < j + 4 then throw .short
  let iccSize := bigEndian data j 4
  let k := j + 4 + iccSize
  if data.size < k then throw .short
  let colors? ← if colorSize = 0 then pure none else
    match Colors.read.on (data.extract (i + 1) j) 0 with
    | .ok (own, _) => pure (some own)
    | .error _ => wrong
  let icc? ← if iccSize = 0 then pure none else
    match (readIcc most).on (data.extract (j + 4) k) 0 with
    | .ok (own, _) => pure (some own)
    | .error _ => wrong
  if (colors?.any (·.hasIcc)) ≠ icc?.isSome then wrong
  match Heif.Gain.Numbers.read (data.extract 3 i) 0 with
  | .ok numbers => return some { numbers, colors?, icc?, map := data.extract k data.size }
  | .error _ => return none

/-! ## Light from the numbers of a coding, the other way of `Shade.written` -/

/-- The light, from 0 to 1, that a number stands for (Table E.6). -/
def Shade.read (own : Shade) (v : Float) : Float :=
  let a := v.abs
  let size :=
    if own.coding.gamma?.isSome then Real.pow a (1 / own.power) else
    match own.coding.transfer with
    | 1 => if v < slope709 * line709 then a / slope709 else Real.pow ((a + less709) / factor709) (1 / own.power)
    | 13 => if a ≤ slopeSrgb * lineSrgb then a / slopeSrgb else Real.pow ((a + lessSrgb) / factorSrgb) (1 / own.power)
    | 16 =>
      let p := Real.pow a (1 / pq4)
      Real.pow (max 0 (p - pq1) / (pq2 - pq3 * p)) (1 / own.power) / own.factor
    | 17 => Real.pow a (1 / own.power) / own.factor
    | 18 => if a * a ≤ 3 * lineHlg then a * a / 3 else (Real.exp ((a - hlgC) / hlgA) + hlgB) / 12
    | _ => a
  if v < 0 then -size else size

/-- What a display shows for the numbers of a coding. HLG says what a scene had, and the display that it is made for takes the light of a color to a power of its own (E.2, for 1,000 cd/m²). -/
def Shade.light (own : Shade) (v : Triple) : Triple :=
  let light : Triple := (own.read v.1, own.read v.2.1, own.read v.2.2)
  if own.coding.gamma?.isNone && own.coding.transfer = 18 then
    let y := dot own.weights light
    let k := if y ≤ 0 then 1 else Real.pow y (1 / (1 + own.whole) - 1)
    (light.1 * k, light.2.1 * k, light.2.2 * k)
  else light

/-- How much light the number 1 is, where 1 is white: white has 203 cd/m² (ISO 21496-1 names it so), PQ goes up to 10,000 cd/m², and HLG to 1,000 on the display that it is made for. -/
def Colors.top (own : Colors) : Float := if own.gamma?.isSome then 1 else match own.transfer with
  | 16 => 10000 / 203
  | 18 => 1000 / 203
  | _ => 1

/-- A linear change from the light of some primaries to that of others, or none that does anything. -/
def Colors.into (own to : Colors) : Triple × Triple × Triple := match (if own.places = to.places then none else Raster.Primaries.between? own.places to.places) with
  | some m => (reals m.rows.1, reals m.rows.2.1, reals m.rows.2.2)
  | none => ((1, 0, 0), (0, 1, 0), (0, 0, 1))

/-- `Heif.Gain.Channel` in numbers of IEEE 754. -/
structure GainChannel where
  least : Float
  range : Float
  power : Float
  baseOffset : Float
  alternateOffset : Float
deriving Inhabited

def GainChannel.of (own : Heif.Gain.Channel) : GainChannel :=
  { least := real own.min, range := real (own.max - own.min), power := real (1 / own.gamma), baseOffset := real own.baseOffset, alternateOffset := real own.alternateOffset }

/-- The logarithm to the base 2 for a stored value (ISO 21496-1, 6.2.1). -/
@[inline] def GainChannel.gain (own : GainChannel) (v : Float) : Float := own.least + own.range * Real.pow (max 0 (min 1 v)) own.power

/-- The light of the alternate image for that of the baseline one (6.3, formula 2). -/
@[inline] def GainChannel.apply (own : GainChannel) (weight gain base : Float) : Float := (base + own.baseOffset) * Real.exp (gain * weight * Real.ln2) - own.alternateOffset

/-- The alternate image of a frame: three planes of colors in the coding `to`, from those in `from_`, with so much of the map as a display with some headroom shows, or all of it. Where the map has another
size its samples are taken between their four neighbors. -/
def GainBox.applied (own : GainBox) (from_ to : Colors) (map : Array Plane) (planes : Array Plane) (headroom? : Option Rat := none) : Array Plane :=
  let weight := real (headroom?.elim own.numbers.fullWeight own.numbers.weight)
  -- For PQ the number 1 is 10,000 cd/m², and for HLG 1,000.
  let one (c : Colors) : Shade := c.shade (if c.transfer = 18 then 1000 else 10000)
  let (first, last) := (one from_, one to)
  let middle := if own.numbers.isInBase then from_ else to
  let (into, out) := (from_.into middle, middle.into to)
  let times (m : Triple × Triple × Triple) (v : Triple) : Triple := (dot m.1 v, dot m.2.1 v, dot m.2.2 v)
  let channels := (GainChannel.of own.numbers.channels.1, GainChannel.of own.numbers.channels.2.1, GainChannel.of own.numbers.channels.2.2)
  let gains := changed map fun (r, g, b) => (channels.1.gain r, channels.2.1.gain g, channels.2.2.gain b)
  let g (c : Nat) : Plane := gains.getD c default
  let p (c : Nat) : Plane := planes.getD c default
  let (width, height) := ((p 0).width, (p 0).height)
  let (w, h) := ((g 0).width, (g 0).height)
  let (up, down) := (from_.top, 1 / to.top)
  let between (plane : Plane) (x y : Nat) : Float :=
    if w = width && h = height then plane.at_ x y else
    let (left, right, across) := Heif.Gain.between x width w
    let (top, bottom, below) := Heif.Gain.between y height h
    let (s, t) := (real across, real below)
    ((plane.at_ left top) * (1 - s) + (plane.at_ right top) * s) * (1 - t) + ((plane.at_ left bottom) * (1 - s) + (plane.at_ right bottom) * s) * t
  let new := FloatArray.emptyWithCapacity (width * height)
  let (a, b, c) := height.fold (init := (new, new, new)) fun y _ all => width.fold (init := all) fun x _ (a, b, c) =>
    let light := first.light ((p 0).at_ x y, (p 1).at_ x y, (p 2).at_ x y)
    let light := times into (light.1 * up, light.2.1 * up, light.2.2 * up)
    let light := (channels.1.apply weight (between (g 0) x y) light.1, channels.2.1.apply weight (between (g 1) x y) light.2.1, channels.2.2.apply weight (between (g 2) x y) light.2.2)
    let light := times out light
    let (r, g, b_) := last.coded (light.1 * down, light.2.1 * down, light.2.2 * down)
    (a.push r, b.push g, c.push b_)
  #[{ width, height, samples := a }, { width, height, samples := b }, { width, height, samples := c }]

/-- The image of a file by its codestream alone, which counts more than any Exif in the file (9.5), and whether it keeps to the level that the file promises, which is 5 where it says none (9.3). One that
doesn't is there all the same: the suite of the standard has one. -/
def File.decoded (own : File) (limits : Limits := {}) : Except Stop (Decoded × Bool) :=
  let anyway : Except Stop (Decoded × Bool) := (decode own.codestream limits).map (·, false)
  match Level.of? own.level with
  | none => anyway
  | some level => match decode own.codestream { limits with level } with
    | .ok image => .ok (image, true)
    | .error (.wrong "M") => anyway
    | .error e => .error e

/-- A file with its gain map in effect: the frames of the alternate image, the right way up, and its colors. A file without a map, or with one that doesn't count, is as it is. -/
def File.alternate (own : File) (limits : Limits := {}) (headroom? : Option Rat := none) : Except Stop (Decoded × Colors) := do
  let (base, _) ← own.decoded limits
  let colors := base.image.coding
  let some box := own.gain? | return (base, colors)
  let some gain ← GainBox.read box limits.icc | return (base, colors)
  -- A map has none itself (9.11).
  let inner ← File.read gain.map limits.samples
  if inner.gain?.isSome then throw (.wrong "9.11")
  -- Colors that only a profile says can't be worked with here.
  let to := (gain.colors?.getD colors)
  if colors.hasIcc || to.hasIcc || colors.space = 2 || to.space = 2 then return (base, colors)
  let (map, _) ← inner.decoded limits
  let some first := map.frames[0]? | throw (.wrong "9.11")
  -- Each of the two says which way up it is, and the map belongs to the image as both are shown.
  let planes := (first.planes.extract 0 3).map (·.turned map.image.turn)
  let frames := base.frames.map fun one =>
    let all := one.planes.map (·.turned base.image.turn)
    { one with planes := gain.applied colors to planes all headroom? ++ all.extract 3 all.size }
  return ({ base with frames, image := { base.image with orientation := 1 } }, to)

end JpegXl
