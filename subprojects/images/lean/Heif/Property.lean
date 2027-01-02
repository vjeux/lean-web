import Heif.Gen.Avif
import Heif.Gen.Iso21496_1
import Heif.Gen.Iso23008_12
import Mp4.Items
import Raster.Bitmap
import Raster.CodePoints

/-!
# What an image item says of itself (ISO/IEC 23008-12, 6.5; ISO/IEC 23000-22, 7.3.6; AVIF 2.2 and 2.3)

Each property is a box, read by the class that a text has for it. `Property` is what it means for the image: some describe it, and three change it. A box of another type, or of a version that its text does not
have, is `other`, and an item that needs such a property is not to be read (ISO/IEC 14496-12, 8.11.14.1).
-/

namespace Heif

open Raster Raster.Sdl Mp4 Gen.Iso23008_12 Gen.Avif Mp4.Gen.Iso14496_12 Mp4.Gen.Av1Isobmff

/-- The classes of all texts that images in such files need. -/
def language : Language := .of (Gen.Iso23008_12.classes ++ Gen.Avif.classes ++ Gen.Iso21496_1.classes ++ Mp4.Gen.Iso14496_12.classes ++ Mp4.Gen.Av1Isobmff.classes) { Mp4.outside with
  -- The flags of a camera's place, by their names (ISO/IEC 23008-12, 6.5.39.1).
  numbers := Mp4.outside.numbers ++ [("pos_x_present", 1), ("pos_y_present", 2), ("pos_z_present", 4), ("orientation_present", 8), ("rot_large_field_size", 16), ("id_present", 32)] }

/-- What the numbers of the colors mean, by ITU-T H.273 (ISO/IEC 14496-12, 12.1.5.3). [ISO/IEC 14496-12: 12.1.5.3/2 to 5] -/
structure Nclx where
  primaries : Nat
  transfer : Nat
  matrix : Nat
  isFull : Bool
deriving Repr, DecidableEq, Inhabited

/-- What holds for an image that has no property for its colors, as if there were an `nclx` one with these numbers (ISO/IEC 23000-22, 7.3.6.4). -/
def Nclx.unsaid : Nclx := { primaries := 1, transfer := 13, «matrix» := 5, isFull := true }

-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/avif/avif_image_decoder.cc#L60-L124
/-- The same for the numbers that say nothing: 2 stands for that, and a reader may take the default then (ISO/IEC 23000-22, 7.3.6.4). Beside a profile the first two are 2, for the profile says them (ISO/IEC 23008-12, 6.5.5.1).
Each of the three is replaced by itself, as Chromium does it (its `GetColorSpace`, under `spec-data/chromium/159.0.8154.112/LICENSE.md`; file 435): what a file says of the others stays. -/
def Nclx.known (own : Nclx) : Nclx :=
  let or (n unsaid : Nat) : Nat := if n = 2 then unsaid else n
  { own with primaries := or own.primaries unsaid.primaries, transfer := or own.transfer unsaid.transfer, «matrix» := or own.matrix unsaid.matrix }

/-- What is said of one channel (ISO/IEC 23008-12, 6.5.6.3 with Table 14 of its second amendment). -/
structure ChannelInformation where
  bits : Nat
  /-- 2, 3 and 4 for the first three channels of the colors, 5 for alpha, where the property says it. -/
  channel : Option Nat := none
  /-- By how many bits the places of its samples are shifted, across and down. -/
  subsampling : Option (Nat × Nat) := none
  /-- Where the middle of its first sample is, from that of the first pixel on. -/
  place : Option (Rat × Rat) := none
deriving Repr, DecidableEq, Inhabited

/-- A clean aperture in exact fractions: how wide and how high it is, and how far its middle is from that of the image (ISO/IEC 14496-12, 12.1.4.1). -/
structure Aperture where
  width : Rat
  height : Rat
  across : Rat
  down : Rat
deriving Repr, DecidableEq, Inhabited

/-- What AV1's configuration says (`av1-isobmff`, 2.3): the bits of a sample, whether there is no color, and by how many bits the places of chroma are shifted. -/
structure Configuration where
  bitDepth : Nat
  isMonochrome : Bool
  subX : Nat
  subY : Nat
deriving Repr, DecidableEq, Inhabited

inductive Property where
  /-- `ispe`: the width and the height of the reconstructed image. -/
  | extents (width height : Nat)
  /-- `pasp`: how wide and how high a pixel is. -/
  | aspect (across down : Nat)
  /-- `colr` with `nclx`. -/
  | colors (own : Nclx)
  /-- `colr` with an ICC profile. -/
  | profile (icc : ByteArray)
  /-- `pixi`. -/
  | channels (all : List ChannelInformation)
  /-- `auxC`: what an auxiliary image is for. -/
  | auxiliary (type : ByteArray)
  /-- `clap`; none when its numbers are no aperture. -/
  | aperture (own : Option Aperture)
  /-- `irot`: quarters of a turn, anti-clockwise. -/
  | rotation (angle : Nat)
  /-- `imir`: 0 when the top and the bottom change places, 1 for the left and the right. -/
  | mirror (axis : Nat)
  /-- `lsel`: which layer is shown. -/
  | layer (id : Nat)
  /-- `a1op`: which operating point is decoded. -/
  | operatingPoint (index : Nat)
  /-- `a1lx`: how many bytes each layer has but the last. -/
  | layerSizes (all : List Nat)
  /-- `av1C`. -/
  | configuration (own : Configuration)
  /-- `clli`: the light of the brightest pixel, and of the average, in cd/m². -/
  | light (maximum average : Nat)
  /-- One that is known, and of which no image here depends: where the picture lies on another one, on which display and in which light it was made, and where the camera stood. It stands as its class has it. -/
  | noted
  /-- One that nothing here reads. -/
  | other
deriving Repr, DecidableEq, Inhabited

namespace Property

/-- Whether it changes the image (6.5.9, 6.5.10 and 6.5.12). -/
def isTransformative : Property → Bool
  | aperture _ | rotation _ | mirror _ => true
  | _ => false

private def ratio (n d : Int) : Option Rat := if 0 < d then some ((n : Rat) / d) else none

/-- `clap` (12.1.4.2): every denominator is above zero, and so are the two sizes. Only an offset can be negative. [ISO/IEC 14496-12: 12.1.4.1/11 to 16; 12.1.4.3/2 to 4, 6] -/
def apertureOf (own : Fields) : Option Aperture := do
  let width ← ratio (own.get CleanApertureBox.cleanApertureWidthN) (own.get CleanApertureBox.cleanApertureWidthD)
  let height ← ratio (own.get CleanApertureBox.cleanApertureHeightN) (own.get CleanApertureBox.cleanApertureHeightD)
  guard (0 < width && 0 < height)
  return { width, height
           across := ← ratio (own.get CleanApertureBox.horizOffN) (own.get CleanApertureBox.horizOffD)
           down := ← ratio (own.get CleanApertureBox.vertOffN) (own.get CleanApertureBox.vertOffD) }

/-- What the two numbers for the samples of chroma say (Table 14): by how many bits their places are shifted, and where the first one is. The second number is that of ITU-T H.273, 8.7, and counts for each direction in which there are
fewer samples. -/
def samplingOf (type location : Nat) : Option ((Nat × Nat) × Rat × Rat) := do
  let (across, down) ← chromaPlace? location
  match type with
  | 0 => some ((0, 0), 0, 0)
  | 1 => some ((1, 0), across, 0)
  | 2 => some ((1, 1), across, down)
  -- The middle of four pixels.
  | 3 => some ((2, 0), 3 * across, 0)
  | 4 => some ((0, 1), 0, down)
  | _ => none

/-- `pixi`: the bits of each channel, and with the flag 1 what more is said of each (6.5.6.3). -/
def channelsOf (own : Fields) : List ChannelInformation :=
  let rounds := own.get PixelInformationProperty.i
  let count := own.get PixelInformationProperty.num_channels
  let bits := (rounds.take count).map (·.get PixelInformationProperty.bits_per_channel)
  -- The second loop stands in a condition, whose record has no name.
  let more := (own.filterMap fun (name, value) => if name.isEmpty then some value.fields else none).flatMap fun inside => inside.get PixelInformationProperty.i
  bits.zipIdx.map fun (bits, i) => match more[i]? with
    | none => { bits }
    | some one =>
      let sampling := do samplingOf (← one.get? PixelInformationProperty.subsampling_type) (← one.get? PixelInformationProperty.subsampling_location)
      { bits, channel := one.get? PixelInformationProperty.channel_idc, subsampling := sampling.map (·.1), place := if sampling.any (·.1 != (0, 0)) then sampling.map (·.2) else none }

/-- What a box of the `ItemPropertyContainerBox` is. [ISO/IEC 14496-12: 12.1.4.1/1; 12.1.5.1/4, 5; 12.1.5.3/1, 6] -/
def of (box : Box) (data : ByteArray) : Property :=
  let read (class_ : Class) (then_ : Fields → Property) : Property := match class_.read language data box.payload box.stop with
    | some fields => then_ fields
    | none => other
  match characters box.type with
  | "ispe" => read ImageSpatialExtentsProperty fun own => extents (own.get ImageSpatialExtentsProperty.image_width) (own.get ImageSpatialExtentsProperty.image_height)
  | "pasp" => read PixelAspectRatioBox fun own => aspect (own.get PixelAspectRatioBox.hSpacing) (own.get PixelAspectRatioBox.vSpacing)
  | "colr" =>
    -- The profile is a class of another text: all behind the type.
    let type := bigEndian data box.payload 4
    if box.stop < box.payload + 4 then other
    else if type = code "rICC" || type = code "prof" then profile (data.extract (box.payload + 4) box.stop)
    else if type = code "nclx" then read ColourInformationBox fun own => colors {
      primaries := own.get ColourInformationBox.colour_primaries
      transfer := own.get ColourInformationBox.transfer_characteristics
      «matrix» := own.get ColourInformationBox.matrix_coefficients
      isFull := own.get ColourInformationBox.full_range_flag = 1 }
    else other
  | "pixi" => read PixelInformationProperty fun own => channels (channelsOf own)
  | "auxC" => read AuxiliaryTypeProperty fun own => auxiliary (own.get AuxiliaryTypeProperty.aux_type)
  | "clap" => read CleanApertureBox fun own => aperture (apertureOf own)
  | "irot" => read ImageRotation fun own => rotation (own.get ImageRotation.angle)
  | "imir" => read ImageMirror fun own => mirror (own.get ImageMirror.axis)
  | "lsel" => read LayerSelectorProperty fun own => layer (own.get LayerSelectorProperty.layer_id)
  -- [operating-point-selector-property-definition/data-1; operating-point-selector-property-syntax/data-1]
  | "a1op" => read OperatingPointSelectorProperty fun own => operatingPoint (own.get OperatingPointSelectorProperty.op_index)
  -- [layered-image-indexing-property-definition/data-1; layered-image-indexing-property-syntax/data-1]
  | "a1lx" => read AV1LayeredImageIndexingProperty fun own => layerSizes (numbers (own.get AV1LayeredImageIndexingProperty.layer_size))
  -- [av1codecconfigurationbox-definition/data-1]
  -- [av1-item-configuration-property/data-1]
  | "av1C" => read AV1CodecConfigurationBox fun own =>
    -- [av1codecconfigurationbox-syntax/data-1]
    let own := (own.get AV1CodecConfigurationBox.av1Config).fields
    configuration {
      bitDepth := if own.get AV1CodecConfigurationRecord.high_bitdepth = 0 then 8 else if own.get AV1CodecConfigurationRecord.twelve_bit = 0 then 10 else 12
      isMonochrome := own.get AV1CodecConfigurationRecord.monochrome = 1
      subX := own.get AV1CodecConfigurationRecord.chroma_subsampling_x
      subY := own.get AV1CodecConfigurationRecord.chroma_subsampling_y }
  | "clli" => read ContentLightLevelBox fun own => light (own.get ContentLightLevelBox.max_content_light_level) (own.get ContentLightLevelBox.max_pic_average_light_level)
  | "rloc" => read RelativeLocationProperty fun _ => noted
  | "mdcv" => read MasteringDisplayColourVolumeBox fun _ => noted
  | "cclv" => read ContentColourVolumeBox fun _ => noted
  | "amve" => read AmbientViewingEnvironmentBox fun _ => noted
  | "reve" => read ReferenceViewingEnvironmentBox fun _ => noted
  | "ndwt" => read NominalDiffuseWhiteBox fun _ => noted
  | "cmin" => read CameraIntrinsicMatrixProperty fun _ => noted
  | "cmex" => read CameraExtrinsicMatrixProperty fun _ => noted
  | _ => other

end Property

/-- The part of an image that an aperture leaves. Its middle is as far from that of the image as the offset says, and both are in the middle of their first and their last pixel (ISO/IEC 14496-12, 12.1.4.1). None if that is no part of the image in
whole pixels, as ISO/IEC 23000-22 asks (7.3.6.7). [ISO/IEC 14496-12: 12.1.4.1/22, 25] -/
def Aperture.crop? (own : Aperture) (width height : Nat) : Option Crop := do
  let along (size : Nat) (clean offset : Rat) : Option (Nat × Nat) := do
    let first := offset + ((size : Rat) - 1) / 2 - (clean - 1) / 2
    guard (clean.den = 1 && first.den = 1 && 0 ≤ first && first + clean ≤ size)
    return (first.num.toNat, clean.num.toNat)
  let (left, w) ← along width own.width own.across
  let (top, h) ← along height own.height own.down
  return { left, top, width := w, height := h }

/-! ## An item with all that is said of it -/

/-- A property of an item, with whether nobody may read the item who does not know it, and the box that has it. -/
structure Owned where
  isEssential : Bool
  type : Nat
  own : Property
deriving Repr, DecidableEq, Inhabited

/-- The properties of an item in its order (ISO/IEC 14496-12, 8.11.14.1). -/
def propertiesOf (m : Meta) (data : ByteArray) (item : Nat) : List Owned :=
  (m.propertiesOf item).map fun (isEssential, box) => { isEssential, type := box.type, own := .of box data }

/-- The first property of which a function gives something. -/
def first {α : Type} (all : List Owned) (of : Property → Option α) : Option α := all.findSome? fun one => of one.own

def extents? (all : List Owned) : Option (Nat × Nat) := first all fun | .extents w h => some (w, h) | _ => none
def nclx? (all : List Owned) : Option Nclx := first all fun | .colors own => some own | _ => none
def profile? (all : List Owned) : Option ByteArray := first all fun | .profile icc => some icc | _ => none
def channels? (all : List Owned) : Option (List ChannelInformation) := first all fun | .channels own => some own | _ => none
def auxiliary? (all : List Owned) : Option ByteArray := first all fun | .auxiliary own => some own | _ => none
/-- [av1codecconfigurationbox-definition/data-1] -/
def configuration? (all : List Owned) : Option Configuration := first all fun | .configuration own => some own | _ => none
def operatingPoint? (all : List Owned) : Option Nat := first all fun | .operatingPoint n => some n | _ => none
def layer? (all : List Owned) : Option Nat := first all fun | .layer n => some n | _ => none
def light? (all : List Owned) : Option (Nat × Nat) := first all fun | .light a b => some (a, b) | _ => none
def aspect? (all : List Owned) : Option (Nat × Nat) := first all fun | .aspect a b => some (a, b) | _ => none

end Heif
