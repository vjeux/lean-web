import Pdf.Gen.Transparency
import Pdf.Graphics.Color
import Pdf.Graphics.Geometry
import Pdf.Graphics.Jpx

/-!
# Images (ISO 32000-2, 8.9)

An image is samples in rows, with a color space and a way to make its colors of them (0x391902f3, 0x61da1b7e, 0x9c691f6f, 0x461ecf55). It
fills the unit square of user space, whatever number of samples it has (8.3.2.4: 0x1905f11d, 0x922f08f3, 0x3b9ef300, 0x081eeef2; 8.9.4,
0xf4c8d6e4).
-/

namespace Pdf

open Raster (Point Transform)

/-- Samples as the filters give them (8.9.3: 0x08446a94, 0x6333bb24, 0x84ff445a, 0x0d7e5260, 0x9ddc2af3). -/
structure Samples where
  width : Nat
  height : Nat
  /-- How many numbers a sample has, and how many bits each of them (table 87, 0xc252828f). -/
  components : Nat
  bits : Nat
  data : ByteArray
deriving Inhabited

namespace Samples

/-- How many bytes a row has: a row begins at a byte (0x90c57d98), and the bits between are nothing (0xc925398e). -/
def rowSize (samples : Samples) : Nat := (samples.width * samples.components * samples.bits + 7) / 8

/-- The numbers of the sample in a column and a row, each from 0 to `2ⁿ - 1`. -/
def at' (samples : Samples) (x y : Nat) : List Nat :=
  let first := 8 * (y * samples.rowSize) + x * samples.components * samples.bits
  (List.range samples.components).map fun i =>
    let start := first + i * samples.bits
    let stop := start + samples.bits
    let bytes := (samples.data.extract (start / 8) ((stop + 7) / 8)).toList
    (bytes.foldl (fun n c => 256 * n + c.toNat) 0 >>> ((8 - stop % 8) % 8)) % 2 ^ samples.bits

/-- So the size of an image and the length of its data go together (7.3.8.2, 0x3e80648b). -/
def isWhole (samples : Samples) : Bool := samples.rowSize * samples.height ≤ samples.data.size

end Samples

/-- An image that says where to paint and where not (8.9.6.2): with one bit for each sample, 0 for what is painted, or 1 where `Decode`
turns that around (0xdefebb54, 0x85f8ba4b, 0x79db25c2, 0x5d777d68; 0xee3334e9). It has no color space (0x8af696fc). -/
structure Stencil where
  samples : Samples
  paintsOnes : Bool
  /-- A viewer can make its edges smooth, and not its color (0xcee2a7b4). -/
  interpolates : Bool
deriving Inhabited

/-- Whether the sample is to be painted. -/
def Stencil.paints (stencil : Stencil) (x y : Nat) : Bool := (stencil.samples.at' x y == [1]) == stencil.paintsOnes

/-- What an image leaves out. Table 87: 0x5aa6be66, 0x3f28a80c, 0x1dcf4d76. -/
inductive ImageMasking where
  | nothing
  /-- What another image says (8.9.6.3: 0x2491b1e0, 0x4b11abd5, 0x7c7e6877, 0x86cf122a). -/
  | stencil (mask : Stencil)
  /-- The colors that are in a range with each of their numbers, before `Decode` (8.9.6.4: 0x0dbe3ced, 0x2930f577, 0xff7e35a7,
  0x30bdf5ef). -/
  | colors (ranges : List (Nat × Nat))
deriving Inhabited

/-- How much of an image is there at each sample, by a gray image of its own (11.6.5.2): values from 0 to 1, with a color that is mixed into
the image already (`Matte`). Table 87: 0x736535ce, 0x434225e5, 0x6aaab237, 0x71ab17f9, 0x2605c893, 0x226ddbd0, 0x35086289, 0xb6278921,
0x89d364e4, 0xf89ba782, 0x54699844. -/
structure SoftImage where
  samples : Samples
  decode : Range
  matte : Option (List Rat)
  interpolates : Bool
deriving Inhabited

/-- An image with colors. -/
structure Image where
  samples : Samples
  space : ColorSpace
  /-- What the least and the greatest number of a component mean (8.9.5.2: 0x82cc8dec, 0x78d2c64f). -/
  decode : List Range
  masking : ImageMasking := .nothing
  soft : Option SoftImage := none
  /-- How its colors are to come out (table 87, 0xb3571de5). Without it the graphics state says that. -/
  intent : Option Intent := none
  /-- A wish that a viewer can leave aside (8.9.5.3; table 87, 0x309a3de6). -/
  interpolates : Bool := false
deriving Inhabited

namespace Image

/-- The number that a sample means (8.9.5.2: 0x4daacd85, 0xc2a8e0b0, 0x35e52328, 0x57f7acd3, 0x46fa85e6). -/
def decoded (range : Range) (bits value : Nat) : Rat := range.1 + value * (range.2 - range.1) / (2 ^ bits - 1)

/-- spec 070 FR13: `Decode` is the interpolation of 7.10.2, from the least sample to the greatest. -/
theorem decoded_eq (range : Range) (bits value : Nat) (h : 0 < bits) :
    decoded range bits value = Function.interpolate value (0, 2 ^ bits - 1) range := by
  have large : (2 : Rat) ≤ 2 ^ bits := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) h
    simpa using (by exact_mod_cast this : ((2 : Nat) : Rat) ≤ ((2 ^ bits : Nat) : Rat))
  unfold decoded Function.interpolate
  have : ¬ ((0 : Rat) = 2 ^ bits - 1) := by grind
  simp only [this, ite_false]
  grind

/-- The color of the sample in a column and a row, in the space of the image: a number that a component can't have becomes the nearest that
it can (0xab97162e). The graphics state has nothing to do with it (8.9.3, 0x6ad7dfc6; 8.6.2, 0x0628ab5e). -/
def colorAt (image : Image) (x y : Nat) : List Rat :=
  image.space.nearest (((image.samples.at' x y).zip image.decode).map fun (value, range) => decoded range image.samples.bits value)

/-- Whether the image itself leaves a sample out (8.9.6.4, 0xda59c215): all of its numbers are in their ranges. -/
def isMaskedOut (image : Image) (x y : Nat) : Bool :=
  match image.masking with
  | .colors ranges => ((image.samples.at' x y).zip ranges).all fun (value, least, greatest) => least ≤ value && value ≤ greatest
  | _ => false

/-- The sample at a place of the unit square (8.9.4): the first row is the upper one, and `(0, 0)` its corner below. The right and the lower
side are not in it. -/
def sampleAt? (samples : Samples) (p : Point) : Option (Nat × Nat) :=
  let (x, y) := (p.x * samples.width, (1 - p.y) * samples.height)
  if 0 ≤ x && x < samples.width && 0 ≤ y && y < samples.height then some (x.floor.toNat, y.floor.toNat) else none

/-- The color at a place of the unit square and how much of it is there, or nothing where the image leaves the page as it is. The masks fill
the same square with samples of their own (8.9.6.3, 0x4b11abd5). Between samples nothing is smoothed. -/
def at? (image : Image) (p : Point) : Option (List Rat × Rat) := do
  let (x, y) ← sampleAt? image.samples p
  if image.isMaskedOut x y then none
  else
    let isPainted : Bool := match image.masking with
      | .stencil mask => (sampleAt? mask.samples p).any fun (x, y) => mask.paints x y
      | _ => true
    guard isPainted
    let part := match image.soft with
      | some soft => ((sampleAt? soft.samples p).map fun (x, y) =>
        ColorSpace.unit.clip (decoded soft.decode soft.samples.bits ((soft.samples.at' x y).headD 0))).getD 1
      | none => 1
    return (image.colorAt x y, part)

/-! ## Reading -/

def wrong : Stop := .wrong ⟨0, .image⟩

/-- The array that holds where an image has none (table 88: 0x81337f5f): from the least to the greatest value of each component, and for a
place in a table the bits as they are. -/
def defaultDecode (space : ColorSpace) (bits : Nat) : List Range :=
  match space with
  | .indexed .. => [(0, 2 ^ bits - 1)]
  | space => space.ranges

/-- spec 070 FR13: without `Decode` the spaces of a device have the arrays of table 88. -/
theorem default_decode_is_that_of_the_table :
    Gen.defaultDecodeArrays.all (fun row => match row.name, row.array with
      | "DeviceGray", some array | "DeviceRGB", some array | "DeviceCMYK", some array =>
        let space : ColorSpace := if row.name == "DeviceGray" then .gray else if row.name == "DeviceRGB" then .rgb else .cmyk
        Function.ranges? { version := ⟨2, 0⟩ } array == some (defaultDecode space 8)
      | _, _ => true) = true := by decide +kernel

/-- The samples of an image from its dictionary (table 87), whose entries have to agree with each other and with the data (8.9.5.1,
0x16138878; table 87: 0x21708539, 0x1c2a2cff). -/
def readSamples (place : Place) (entries : Dictionary) (data : ByteArray) (components bits : Nat) (limits : Limits) : Except Stop Samples :=
  do
  let number (entry : Entry) : Nat := match Gen.Image.get place entries entry with
    | some (.integer n) => n.toNat
    | _ => 0
  let samples : Samples :=
    { width := number Gen.Image.Width, height := number Gen.Image.Height, components, bits
      data := ← Pdf.decoded place entries data limits }
  if 0 < samples.width && 0 < samples.height && [1, 2, 4, 8, 16].contains bits && samples.isWhole then return samples else throw wrong

def flag (place : Place) (entries : Dictionary) (entry : Entry) : Bool := Gen.Image.get place entries entry == some (.boolean true)

/-- An image whose `ImageMask` is true (table 87: 0xac4184b4, 0xd3831bbb, 0xd2b67e93, 0x2976f61c): its samples have one bit, and a color
space or a mask says nothing. -/
def readStencil (place : Place) (entries : Dictionary) (data : ByteArray) (limits : Limits) : Except Stop Stencil := do
  let (entries, data, _) ← Filter.Jpx.withoutFilter place entries data limits
  let bits := Gen.Image.get place entries Gen.Image.BitsPerComponent
  if bits.isSome && bits != some (.integer 1) then throw wrong
  let paintsOnes ← match (Gen.Image.get place entries Gen.Image.Decode).map (Function.numbers? place) with
    | none | some (some [0, 1]) => pure false
    | some (some [1, 0]) => pure true
    | _ => throw wrong
  return { samples := ← readSamples place entries data 1 1 limits, paintsOnes, interpolates := flag place entries Gen.Image.Interpolate }

/-- The gray image that a soft mask is (11.6.5.2, table 143). It is an image like any other but for what table 143 says (11.6.5.2,
0x441825fb; table 143: 0xce030ca6, 0x0f14afc5, 0x139ceeed, 0xa8528a8e, 0xcc38f226, 0xd5d9b9f4, 0xb6c1b4bd). -/
def readSoft (place : Place) (object : Object) (limits : Limits) : Except Stop SoftImage := do
  let .stream entries data := place.follow object | throw wrong
  let (entries, data, colors) ← Filter.Jpx.withoutFilter place entries data limits
  let get := Gen.Image.get place entries
  let some (.integer bits) := get Gen.Image.BitsPerComponent | throw wrong
  if get Gen.Image.ColorSpace != some (.name "DeviceGray") || colors.any (· ≠ 1) then throw wrong
  let decode ← match (get Gen.Image.Decode).map (Function.ranges? place) with
    | none => pure ColorSpace.unit
    | some (some [range]) => pure range
    | _ => throw wrong
  let samples ← readSamples place entries data 1 bits.toNat limits
  return {
    samples, decode, interpolates := flag place entries Gen.Image.Interpolate
    matte := (Gen.SoftMaskImage.get place entries Gen.SoftMaskImage.Matte).bind (Function.numbers? place) }

/-- JPEG 2000 has as many colors as the space of its image (7.4.9, 0x37b5d18b). -/
def withColors (colors : Option Nat) (space : ColorSpace) : Except Stop ColorSpace :=
  if colors.any (· ≠ space.size) then .error wrong else .ok space

theorem withColors_ok {colors : Option Nat} {space found : ColorSpace} (h : withColors colors space = .ok found) : found = space := by
  unfold withColors at h
  split at h
  · cases h
  · cases h; rfl

/-- An image with colors (table 87). A soft mask of its own comes before any other mask (0xa03660b6, 0x3ec9649d; 11.6.5.2; 11.6.4.3: 0x2f9b7720, 0xb18dc470). Its space says
how many components a sample has (8.9.3, 0xb80ccae9). JPEG 2000 can say its space, its bits and its mask itself (0x7366cce8, 0x966b9bc2, 0x5ed6f2b9,
0x100a4c78, 0x04c3ca5e; 7.4.9). -/
def readImage (place : Place) (resources : Dictionary) (entries : Dictionary) (data : ByteArray) (limits : Limits := {})
    : Except Stop Image := do
  let (entries, data, colors) ← Filter.Jpx.withoutFilter place entries data limits
  let get := Gen.Image.get place entries
  let some space := get Gen.Image.ColorSpace | throw wrong
  -- 0x1f4e8c0c
  let space ← withColors colors (← ColorSpace.read place resources space limits)
  -- JPEG 2000 has as many colors as the space (7.4.9, 0x37b5d18b).
  if space matches .pattern _ then throw wrong
  let some (.integer bits) := get Gen.Image.BitsPerComponent | throw wrong
  let samples ← readSamples place entries data space.size bits.toNat limits
  let decode ← match (get Gen.Image.Decode).map (Function.ranges? place) with
    | none => pure (defaultDecode space samples.bits)
    | some (some ranges) => if ranges.length = space.size then pure ranges else throw wrong
    | some none => throw wrong
  let soft ← (get Gen.Image.SMask).mapM (readSoft place · limits)
  let masking ← match soft, (get Gen.Image.Mask).map place.follow with
    | none, some (.stream entries data) => pure (.stencil (← readStencil place entries data limits))
    | none, some (.array items) =>
      let numbers := items.filterMap fun item => match place.follow item with
        | .integer n => if 0 ≤ n && n < 2 ^ samples.bits then some n.toNat else none
        | _ => none
      if numbers.length = 2 * space.size && items.length = numbers.length then pure (.colors (pairs numbers)) else throw wrong
    | none, some _ => throw wrong
    | _, _ => pure .nothing
  let intent := match get Gen.Image.Intent with
    | some (.name name) => some (Intent.of name)
    | _ => none
  return { samples, space, decode, masking, soft, intent, interpolates := flag place entries Gen.Image.Interpolate }
where
  pairs : List Nat → List (Nat × Nat)
    | a :: b :: rest => (a, b) :: pairs rest
    | _ => []

/-! ## Images in a content stream (8.9.7) -/

/-- The dictionary of an image between `BI` and `ID` with the whole names of its keys and values (tables 91 and 92). Where a key is there
both ways, the short one counts (0xcc867013), and what is not in the table says nothing (0xc55ae13a). A color space that is no device's and
no table is the name of a resource (0x2c774542, 0xa7205bec). Only an image in the stream can have the short ones (8.9.7, 0x92c4d21e). -/
def inlineEntries (entries : Dictionary) (spaces : Dictionary) : Dictionary :=
  Gen.inlineImageKeys.filterMap fun key => do
    let value ← (key.short.bind fun short => entries.lookup short) <|> entries.lookup key.name
    let whole (object : Object) : Object := match object with
      | .name name => .name (((Gen.inlineImageValues.find? (·.short == some name)).map (·.name)).getD name)
      | object => object
    let value := match key.name, value with
      | "ColorSpace", .name name => if (Gen.inlineImageValues.any fun one => one.short == some name || one.name == name) then
        whole (.name name) else (spaces.lookup name).getD (.name name)
      | "ColorSpace", .array items | "Filter", .array items => .array (items.map whole)
      | "Filter", value => whole value
      | _, value => value
    return (key.name, value)

/-- The filters that an inline image can't have (0x1c0c8237, 0x11478b3b; 7.4.9, 0x5a09fd04), for it has no names for them. -/
def isForInline (filter : String) : Bool := !["JBIG2Decode", "Crypt", "JPXDecode"].contains filter

end Image

end Pdf
