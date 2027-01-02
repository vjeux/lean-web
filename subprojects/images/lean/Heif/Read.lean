import Codecs.Av1.Decode
import Heif.Gain
import Heif.Mini
import Heif.Transform
import Images.Limits
import Mp4.Tracks
import Raster.Luma

/-!
# The image of an item (ISO/IEC 23008-12, 6.3 and 6.6; ISO/IEC 23000-22, 6.6; AVIF 2, 3 and 4)

An item is a coded image, or it is made of other items by the operation that its type names. What comes out of that is its reconstructed image, and with the properties that change it, one after the other, the output
image, which another item can take as its input. An item that nothing here can read is none, so that its place in a group of alternatives goes to the next one.

`Profile` says where a browser leaves the texts. `Profile.text` does what they say.
-/

namespace Heif

open Raster Raster.Real Raster.Sdl Mp4 Images

/-- Why a track is not shown. -/
inductive NoTrack where
  /-- There is none, or it says that it is not there (ISO/IEC 14496-12, 8.3.2.3). -/
  | missing
  /-- Its handler is none for pictures (7.2.2), or it has no samples. -/
  | noPictures
  /-- Its tables do not say where its samples are. -/
  | noSamples (why : NoSamples)
  /-- It is not said how its samples are coded, or that is not known. -/
  | unknown
  /-- What it says of itself is against the text. -/
  | wrong
  /-- The bytes of a sample are not there. -/
  | noData (sample : Nat) (why : NoData)
  /-- Its codec does not decode a sample. -/
  | codec (sample : Nat)
  | limit (of : Limit)
deriving Repr, DecidableEq, Inhabited

/-- Why there is no image. -/
inductive Stop where
  /-- The brands do not say that it is such a file. -/
  | brand
  /-- It has no `MetaBox` for images, or none that can be read. -/
  | noItems
  /-- There is no primary item. -/
  | noPrimary
  /-- An item that is asked for is not there, or is no image. -/
  | noImage (item : Nat)
  /-- An item says that it isn't to be shown, and nobody has asked for it by its number (ISO/IEC 23008-12, 6.4.2). -/
  | hidden (item : Nat)
  /-- A type of item, or a property that an item needs, or a version, is not known: the item is passed over. -/
  | unknown (item : Nat)
  /-- What an item says of itself is against the text. -/
  | wrong (item : Nat)
  /-- It's protected, and nothing here knows how. -/
  | isProtected (item : Nat)
  /-- An expression that is none makes the whole file an invalid one (AVIF 4.2.3.4). -/
  | invalidFile
  /-- Its bytes are not there. -/
  | noData (item : Nat) (why : NoData)
  /-- Its codec does not decode it. -/
  | codec (item : Nat)
  /-- An item that is made of itself. -/
  | cycle
  | limit (of : Limit)
  /-- A track that is asked for is not shown. -/
  | track (id : Nat) (why : NoTrack)
deriving Repr, DecidableEq, Inhabited

/-- Whether an item is passed over when it is one of several alternatives, and the next one is tried: that is so for whatever a reader cannot decode, and for what is beyond the limits that it was given
(ISO/IEC 23000-22, 6.6). -/
def Stop.isPassedOver (own : Stop) : Bool := own != .invalidFile

/-- Where readers differ. -/
structure Profile where
  /-- The types of derived items that are known. -/
  derived : List String := ["grid", "iden", "iovl", "sato", "tmap"]
  /-- The properties that change an image and are known. -/
  changes : List String := ["clap", "irot", "imir"]
  /-- Whether an item is read that says what it has in an unknown property. -/
  known : List String := ["ispe", "pasp", "colr", "pixi", "auxC", "av1C", "clli", "lsel", "a1op", "a1lx", "rloc", "mdcv", "cclv", "amve", "reve", "ndwt", "cmin", "cmex"]
  /-- Whether the alternatives of the primary item are looked at. -/
  hasAlternatives : Bool := true
  /-- Whether a primary item is shown that says that it is hidden, as in all three browsers (file 002). -/
  showsHidden : Bool := false
  /-- Whether an expression runs on the transparency of its images, too, as in Chromium. -/
  computesAlpha : Bool := false
  /-- Names by which an auxiliary image is known as transparency: that of AVIF, and that of HEVC, which HEIF has beside it for images of any codec (ISO/IEC 23008-12, 6.9.1 and B.2.4.1). -/
  alpha : List String := ["urn:mpeg:mpegB:cicp:systems:auxiliary:alpha", "urn:mpeg:hevc:2015:auxid:1"]
deriving Repr, Inhabited

def Profile.text : Profile := {}

/-- What an item gives, with what is said of it. -/
structure Item where
  image : Image
  colors : Nclx
  profile : Option ByteArray := none
  light : Option (Nat × Nat) := none
  /-- How wide and how high a pixel is: 1 and 1 where nothing says it. -/
  aspect : Nat × Nat := (1, 1)
  /-- How large a track wants its pictures: that goes before the shape of a pixel (ISO/IEC 14496-12, 8.3.2.1). -/
  size? : Option (Nat × Nat) := none
  /-- Whether the colors are multiplied by the transparency. -/
  isPremultiplied : Bool := false
  /-- What makes of it the image for another display. -/
  gain? : Option Gain := none
deriving Inhabited

/-- One with its transparency, which is made as large as the image where it has another size (6.9.1). Its chroma counts for nothing, and the nearest sample is taken where there are fewer or more. -/
def Item.withAlpha (own alpha : Item) (isPremultiplied : Bool) : Item :=
  let (w, h) := (own.image.width, own.image.height)
  let (aw, ah) := (alpha.image.width, alpha.image.height)
  let plane := if (aw, ah) = (w, h) then alpha.image.planes.getD 0 default
    else Image.plane w h fun x y => alpha.image.sample 0 ((2 * x + 1) * aw / (2 * w)) ((2 * y + 1) * ah / (2 * h))
  { own with image := { own.image with alpha? := some (alpha.image.bitDepth, plane) }, isPremultiplied }

/-- The colors of a pixel by the matrix and the range of the image, with the nearest samples of chroma, and its transparency. A color that is multiplied by that is divided by it again. None for a matrix that nothing here
knows. -/
def Item.color? (own : Item) (x y : Nat) : Option ((Rat × Rat × Rat) × Rat) := do
  let image := own.image
  let one (p : Nat) : Nat := (image.sample p x y).toNat
  let (r, g, b) ← if image.isMonochrome then let v := Luma.unscaled image.bitDepth own.colors.isFull (one 0); some (v, v, v)
    else Luma.color? own.colors.matrix (Luma.weights? own.colors.matrix (Primaries.ofCode? own.colors.primaries)) image.bitDepth own.colors.isFull (one 0) (one 1) (one 2)
  let alpha : Rat := match image.alpha? with
    | some (bits, p) => ((p.sample x y).toNat : Rat) / ((2 ^ bits : Nat) - 1)
    | none => 1
  let back (v : Rat) : Rat := if own.isPremultiplied then (if alpha = 0 then 0 else v / alpha) else v
  return ((back r, back g, back b), alpha)

/-- The image that its gain map makes of it for a display with so much headroom, or without one the alternate image, for which the map counts in whole (ISO 21496-1, 6). It has the colors of the alternate image
(B.2) and three samples for each pixel. None when the colors of one of the two are said in a way that nothing here reads: by a profile, or by numbers that have no function. -/
def Item.applied? (own : Item) (gain : Gain) (headroom : Option Rat := none) : Option Item := do
  let weight := headroom.elim gain.numbers.fullWeight gain.numbers.weight
  if weight = 0 then return { own with gain? := none }
  guard (own.profile.isNone && gain.profile.isNone && 0 < gain.map.width && 0 < gain.map.height)
  let from_ ← Coding.ofCodes? own.colors.primaries own.colors.transfer own.colors.matrix
  let to ← Coding.ofCodes? gain.colors.primaries gain.colors.transfer gain.colors.matrix
  let p := from_.curve.digits
  let table ← Gain.Table.of? gain.map gain.mapColors gain.numbers.channels p
  -- Light of the primaries of one of the two, so that one of these does nothing (B.2).
  let space := if gain.numbers.isInBase then from_.primaries else to.primaries
  let into ← from_.primaries.between? space
  let out ← space.between? to.primaries
  let weights := Luma.weights? gain.colors.matrix (Primaries.ofCode? gain.colors.primaries)
  let (red, green, blue) := gain.numbers.channels
  let (w, h) := (own.image.width, own.image.height)
  let all ← (Array.range (w * h)).mapM fun i => do
    let (x, y) := (i % w, i / w)
    let (r, g, b) := Coding.times p into (← from_.light (← own.color? x y).1)
    let (column, row) := gain.laid.place x y
    let (gr, gg, gb) := table.at_ p gain.size.1 gain.size.2 column row
    let (r, g, b) ← to.numbers (Coding.times p out (← red.apply p weight gr r, ← green.apply p weight gg g, ← blue.apply p weight gb b))
    -- What is outside of the colors of the alternate image becomes the nearest number for each of the three (B.2 asks for some way, and leaves open which).
    let inside (v : Interval) : Rat := max 0 (min 1 v.middle.toRat)
    Luma.samples? gain.colors.matrix weights gain.bits gain.colors.isFull (inside r) (inside g) (inside b)
  let plane (of : Nat × Nat × Nat → Nat) : Codecs.Plane := { width := w, height := h, samples := all.map fun one => (of one).toUInt16 }
  return { own with image := { own.image with bitDepth := gain.bits, subX := 0, subY := 0, planes := #[plane (·.1), plane (·.2.1), plane (·.2.2)], chromaPlace? := none }, colors := gain.colors, light := gain.light
                    isPremultiplied := false, gain? := none }

/-- A file, and what there is to read it by. -/
structure Source where
  own : Meta
  around : Around
  brands : FileType
  profile : Profile := .text
  limits : Limits := {}

namespace Source

def typeOf (s : Source) (item : Nat) : String := ((s.own.infoOf[item]?).map fun own => characters own.type).getD ""

/-- The properties of an item that are known. None when it says that nobody may read it without one that is not (ISO/IEC 14496-12, 8.11.14.1). [ISO/IEC 14496-12: 8.11.14.1/10, 11] -/
def properties? (s : Source) (item : Nat) : Option (List Owned) :=
  let all := propertiesOf s.own s.around.file item
  let isKnown (one : Owned) : Bool := one.own != .other && (s.profile.known ++ s.profile.changes).contains (characters one.type)
  if all.any fun one => one.isEssential && !isKnown one then none else some (all.filter isKnown)

/-- What the texts ask of the properties of an item: at most one of a kind (6.5), but two of the colors, a profile and numbers (6.5.5.1), and any number of places of the camera (6.5.39.1). [av1-item-configuration-property/data-1; layered-image-indexing-property-definition/data-1; operating-point-selector-property-definition/data-1] -/
def areDistinct (all : List Owned) : Bool := ((all.filter (·.type != code "cmex")).map fun one => (one.type, one.own matches .profile _)).Nodup

/-- How an image lies by its properties, one after the other as the item has them (6.3). Of those that are not essential any set can be applied; here it is all of them. Nothing else turns an image: what
its Exif says of that counts for nothing (ISO/IEC 23000-22, 7.3.10.1). None when an aperture cannot be. -/
def lie (all : List Owned) (image : Image) : Option Laid :=
  all.foldlM (init := Laid.whole image.width image.height) fun l one => match one.own with
    | .rotation angle => some (l.turned angle)
    | .mirror axis => some (l.mirrored axis)
    | .aperture own => do return l.cropped (← (← own).crop? l.size.1 l.size.2)
    | _ => some l

/-- The frame of a coded image: of the operating point that `a1op` names, or of the first one, the layer that `lsel` names, or the last one (AVIF 2.3.2). -/
def frame? (s : Source) (item : Nat) (all : List Owned) (data : ByteArray) : Except Stop Codecs.Frame := do
  let layer := (layer? all).filter (· != 0xFFFF)
  let choices : Codecs.Av1.Choices := { operatingPoint := (operatingPoint? all).getD 0, layers := if layer.isSome then .all else .highest }
  let limits : Codecs.Av1.Limits := match s.limits.pixels with
    | some most => { samples := most }
    | none => {}
  let decoded := Codecs.Av1.decode data (Codecs.Av1.start choices .libraries limits)
  if let .limit _ := decoded.ended then throw (.limit .pixels)
  if decoded.ended != .done then throw (.codec item)
  let frames := decoded.output.2
  let chosen : Option Codecs.Frame := match layer with
    | some id => frames.reverse.find? fun (one : Codecs.Frame) => one.spatial = id
    | none => frames.getLast?
  let some frame := chosen | throw (Stop.codec item)
  return frame

/-- The bytes of an item. -/
def bytes (s : Source) (item : Nat) : Except Stop ByteArray := match s.own.bytes s.around item with
  | .ok data => .ok data
  | .error why => .error (.noData item why)

/-- Which item is the transparency of one: an auxiliary image by a name for it (6.4.5, 6.9.1). -/
def alphaOf? (s : Source) (item : Nat) : Option Nat := (s.own.referring item "auxl").find? fun other =>
  match s.properties? other with
  | some all => (auxiliary? all).any fun type => s.profile.alpha.any (·.toUTF8 == type)
  | none => false

/-- What holds for the colors of an item: without a property the default (7.3.6.4). [ISO/IEC 14496-12: 12.1.5.1/8] -/
def colorsOf (all : List Owned) : Nclx := ((nclx? all).getD .unsaid).known

/-- The color of an overlay's canvas as samples of an image: red, green, blue and alpha have 16 bits each, and the first three are those of sRGB (6.6.2.2.3), so they become the numbers that this color has in the image. Where nothing here knows the image's
function or primaries they stay as they are. -/
def fillOf (colors : Nclx) (bits : Nat) (isMonochrome : Bool) (own : List Nat) : Array UInt16 × UInt16 :=
  let part (i : Nat) : Rat := (own[i]?.getD 0 : Rat) / 65535
  let alpha := (roundAway (part 3 * ((2 ^ bits : Nat) - 1))).toNat.toUInt16
  let number := if isMonochrome && colors.matrix = 0 then 5 else colors.matrix
  let (r, g, b) := if (colors.primaries, colors.transfer) = (1, 13) then (part 0, part 1, part 2) else ((do
    let from_ ← Coding.ofCodes? 1 13 0
    let to ← Coding.ofCodes? colors.primaries colors.transfer colors.matrix
    let (r, g, b) ← to.numbers (Coding.times from_.curve.digits (← from_.primaries.between? to.primaries) (← from_.light (part 0, part 1, part 2)))
    let inside (v : Interval) : Rat := max 0 (min 1 v.middle.toRat)
    return (inside r, inside g, inside b)) : Option (Rat × Rat × Rat)).getD (part 0, part 1, part 2)
  match Luma.samples? number (Luma.weights? number (Primaries.ofCode? colors.primaries)) bits colors.isFull r g b with
  | some (y, cb, cr) => (if isMonochrome then #[y.toUInt16] else #[y.toUInt16, cb.toUInt16, cr.toUInt16], alpha)
  | none => (#[0, 0, 0], alpha)

mutual
/-- The output image of an item without its transparency, so many steps deep: what its codec decodes, or what its operation makes of the images that it refers to, and then its properties (6.3). -/
def output (s : Source) : (steps : Nat) → (item : Nat) → Except Stop Item
  | 0, _ => .error .cycle
  | steps + 1, item => do
    let some info := s.own.infoOf[item]? | throw (.noImage item)
    -- What is protected in a way that nobody here knows is not decoded (10.2.2.2), and an image that MIAF knows is not protected (ISO/IEC 23000-22, 7.2.1.8).
    if info.protection != 0 then throw (.isProtected item)
    let some all := s.properties? item | throw (.unknown item)
    if !areDistinct all then throw (.wrong item)
    let some (width, height) := extents? all | throw (.wrong item)
    if width = 0 || height = 0 then throw (.wrong item)
    if let some why := s.limits.beyond? width height then throw (.limit why)
    let own ← reconstructed s steps item all
    -- `ispe` says the size of the reconstructed image (6.5.3.3).
    if own.image.width != width || own.image.height != height then throw (.wrong item)
    let some l := lie all own.image | throw (.wrong item)
    -- What says how something is is about the image before it is turned (6.5.1), and so is the shape of a pixel.
    let out := { own with image := if l = Laid.whole width height then own.image else own.image.laid l, aspect := l.orientation.aspect ((aspect? all).getD (1, 1)) }
    -- What an item with a gain map says of its colors is about the alternate image.
    return match own.gain? with
      | some gain => { out with gain? := some { gain with laid := l } }
      | none => { out with colors := colorsOf all, profile := profile? all, light := light? all }

def reconstructed (s : Source) : (steps : Nat) → (item : Nat) → List Owned → Except Stop Item
  | 0, _, _ => .error .cycle
  | steps + 1, item, all => do
    let type := s.typeOf item
    if type == "av01" then
      -- Without its configuration no decoder starts (6.5.2).
      -- [av1-item-configuration-property/data-1]
      if (configuration? all).isNone then throw (.wrong item)
      let frame ← frame? s item all (← bytes s item)
      -- Where chroma is, by the property if there is one, and else as the frame says it.
      let image := Image.ofFrame frame
      return { image := { image with chromaPlace? := ((channels? all).bind (·.findSome? (·.place))) <|> image.chromaPlace? }, colors := .unsaid }
    if !s.profile.derived.contains type then throw (.unknown item)
    let inputs := s.own.refersTo item "dimg"
    -- An item has one reference to what it is made of, and no second one (6.6.1).
    if (s.own.references.filter fun one => one.from_ = item && one.type = code "dimg").length != 1 then throw (.wrong item)
    let images ← outputs s steps inputs
    match type with
    | "iden" => match images with
      | [one] => return one
      | _ => throw (.wrong item)
    | "grid" =>
      let body ← bytes s item
      if body[0]?.any (· != 0) then throw (.unknown item)
      let some own := Gen.Iso23008_12.ImageGrid.read language body 0 body.size | throw (.wrong item)
      let (columns, rows) := (own.get Gen.Iso23008_12.ImageGrid.columns_minus_one + 1, own.get Gen.Iso23008_12.ImageGrid.rows_minus_one + 1)
      let (width, height) := (own.get Gen.Iso23008_12.ImageGrid.output_width, own.get Gen.Iso23008_12.ImageGrid.output_height)
      if let some why := s.limits.beyond? width height then throw (.limit why)
      let some image := Image.grid? columns rows width height (images.map (·.image)).toArray | throw (.wrong item)
      -- Whether colors are multiplied by the transparency is said of each image, and here of all of them together.
      let isPremultiplied := images.any fun one => one.image.alpha?.isSome && one.isPremultiplied
      if isPremultiplied && !images.all fun one => one.image.alpha?.isNone || one.isPremultiplied then throw (.unknown item)
      return { image, colors := .unsaid, isPremultiplied }
    | "iovl" =>
      let body ← bytes s item
      if body[0]?.any (· != 0) then throw (.unknown item)
      let some own := Gen.Iso23008_12.ImageOverlay.read language body 0 body.size { numbers := [("reference_count", inputs.length)] } | throw (.wrong item)
      let (width, height) := (own.get Gen.Iso23008_12.ImageOverlay.output_width, own.get Gen.Iso23008_12.ImageOverlay.output_height)
      if let some why := s.limits.beyond? width height then throw (.limit why)
      let some first := images.head? | throw (.wrong item)
      let fill := fillOf (colorsOf all) first.image.bitDepth first.image.isMonochrome ((own.get Gen.Iso23008_12.ImageOverlay.j).map (·.get Gen.Iso23008_12.ImageOverlay.canvas_fill_value))
      let places := (own.get Gen.Iso23008_12.ImageOverlay.i).map fun one => (one.get Gen.Iso23008_12.ImageOverlay.horizontal_offset, one.get Gen.Iso23008_12.ImageOverlay.vertical_offset)
      let some image := Image.overlay? width height fill (Image.nothingOf (colorsOf all).matrix (colorsOf all).isFull first.image.bitDepth) ((images.map fun one => (one.image, one.isPremultiplied)).zip places) | throw (.wrong item)
      return { image, colors := .unsaid }
    | "sato" =>
      match Transform.read (← bytes s item) inputs.length with
      | .error .unknown => throw (.unknown item)
      | .error .invalid => throw .invalidFile
      | .ok program =>
        -- The bits of its samples are those of its `pixi` (AVIF 4.2.3.1).
        let some said := channels? all | throw (.wrong item)
        let some channel := said.head? | throw (.wrong item)
        -- An image here has one number of bits for all its channels, as in Chromium: one that says several is passed over.
        if channel.bits = 0 || 16 < channel.bits || said.any (·.bits != channel.bits) then throw (.unknown item)
        -- Of those that it names transparency and depth are no colors (Amendment 2, Table 13).
        let own := (said.filter fun one => one.channel != some 5 && one.channel != some 6).length
        let some image := program.image? channel.bits (Transform.ranges (colorsOf all) channel.bits) own s.profile.computesAlpha (images.map (·.image)).toArray | throw (.wrong item)
        return { image, colors := .unsaid, isPremultiplied := image.alpha?.isSome && images.any (·.isPremultiplied) }
    | "tmap" => match images with
      | [base, map] =>
        let body ← bytes s item
        if body[0]?.any (· != 0) then throw (.unknown item)
        match Gain.Numbers.read body 1 with
        | .error .short => throw (.wrong item)
        -- The image is shown as it is (ISO 21496-1, C.2.3).
        | .error _ => return base
        | .ok numbers =>
          let hasColors := (nclx? all).isSome || (profile? all).isSome
          let some bits := ((channels? all).bind (·.head?)).elim (some base.image.bitDepth) fun one => if 0 < one.bits && one.bits ≤ 16 then some one.bits else none | throw (.unknown item)
          return { base with gain? := some {
            numbers, map := map.image, mapColors := map.colors, bits, light := light? all
            -- Without colors of its own the alternate image has those of the baseline one (ISO 21496-1, 5.3.3).
            colors := if hasColors then colorsOf all else base.colors, profile := if hasColors then profile? all else base.profile
            size := (base.image.width, base.image.height), laid := .whole base.image.width base.image.height } }
      | _ => throw (.wrong item)
    | _ => throw (.unknown item)

def outputs (s : Source) : (steps : Nat) → (items : List Nat) → Except Stop (List Item)
  | 0, _ => .error .cycle
  | _, [] => .ok []
  | steps + 1, item :: more => do
    let one ← withAlpha s steps item
    -- For another item a gain map has been applied in whole (Amendment 1, 6.6.2.4.1).
    let some one := one.gain?.elim (some one) fun gain => one.applied? gain | throw (.unknown item)
    return one :: (← outputs s steps more)

/-- An item with its transparency. -/
def withAlpha (s : Source) : (steps : Nat) → (item : Nat) → Except Stop Item
  | 0, _ => .error .cycle
  | steps + 1, item => do
    let own ← output s steps item
    match alphaOf? s item with
    | none => return own
    | some other =>
      return own.withAlpha (← output s steps other) ((s.own.refersTo item "prem").contains other)
end

/-- How deep items can be made of others: each step takes one that was not there before, and `outputs` counts the items of a list, too. -/
def steps (s : Source) : Nat := 4 * (s.own.infos.length + (s.own.references.map (·.to.length)).sum + 4)

end Source

/-! ## Files -/

/-- A file by its boxes: its brands, and the items of its `MetaBox`, which are images when its handler says `pict` (6.2). -/
def source (file : ByteArray) (profile : Profile := .text) (limits : Limits := {}) : Except Stop Source := do
  let all := (fileBoxes file).all
  let some brands := fileType? file all | throw .brand
  -- One with the short box is read as the file that it stands for (ISO/IEC 23008-12, O.1).
  let short := if (first? all "meta").isSome then none else (first? all "mini").bind fun box => (Mini.expand file brands box).map fun file => (file, (fileBoxes file).all)
  let (file, all) := short.getD (file, all)
  let some brands := fileType? file all | throw .brand
  let some own := (known? all file "meta" Mp4.Gen.Iso14496_12.MetaBox).bind (·.meta? file) | throw .noItems
  if own.handler != some (code "pict") then throw .noItems
  if !brands.has "avif" then throw .brand
  return { own, around := { file }, brands, profile, limits }

/-- What a renderer gets from an item (ISO/IEC 23000-22, 6.7): its planes, with what their numbers mean. A profile goes before the numbers of H.273. [ISO/IEC 14496-12: 12.1.4.1/2, 5, 9, 10;
12.1.4.3/1; 12.1.6.1/2] -/
def Item.picture (own : Item) : Picture where
  width := own.image.width
  height := own.image.height
  planes := own.image.rasterPlanes own.colors.matrix
  alpha := if own.image.alpha?.isNone then .none else if own.isPremultiplied then .premultiplied else .straight
  space := match own.profile with
    | some icc => .profile icc
    | none => .codePoints own.colors.primaries own.colors.transfer
  «matrix» := own.colors.matrix
  isFull := some own.colors.isFull
  -- One side stays as it is, and the other one gets longer.
  display? :=
    let (across, down) := own.aspect
    let size := own.size?.getD <|
      if across = down || across = 0 || down = 0 then (own.image.width, own.image.height)
      else if down < across then ((roundAway ((own.image.width * across : Nat) / (down : Rat))).toNat, own.image.height)
      else (own.image.width, (roundAway ((own.image.height * down : Nat) / (across : Rat))).toNat)
    if size = (own.image.width, own.image.height) then none else some size
  light? := own.light.map fun (maximum, average) => { maximum := if maximum = 0 then none else some maximum, maximumOfAverages := if average = 0 then none else some average }

end Heif
