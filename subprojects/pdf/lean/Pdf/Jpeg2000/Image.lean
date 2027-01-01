import Pdf.Jpeg2000.Boxes
import Pdf.Jpeg2000.Picture

/-!
# An image of JPEG 2000 with what its file says of it (ITU-T T.800, I.3 and I.5.3)

A codestream has components. A JP2 file says which channels these are, through a palette or as they are, and what each channel is for: a color, or how
much of the colors is there.
-/

namespace Pdf.Jpeg2000

/-- A channel: its samples, and what they are (tables I.16 and I.17). -/
structure ChannelPlane where
  /-- Its number among all channels, which several definitions can share. -/
  index : Nat := 0
  plane : Plane
  /-- 0 for a color, 1 for opacity, 2 for opacity that the colors have in them already, and other numbers for what isn't said. -/
  kind : Nat := 0
  /-- The color that it is, or that it is the opacity of, from 1 on; 0 for all of them, and 65,535 for none. -/
  association : Nat := 0
deriving Repr, Inhabited

structure Image where
  size : Size
  channels : Array ChannelPlane
  /-- What says the color space, where a file does (I.5.3.3), and whether the file is by its brand one of another text (I.5.2), as of T.801. -/
  colors : List ColorSpecification := []
  isExtended : Bool := false
  /-- What the header of a file says, for those who want more of it. -/
  header : Option FileHeader := none
  faults : List Fault := []
deriving Inhabited

namespace Image

/-- The greatest number that divides the distances of all samples (I-1). -/
def divisor (size : Size) : Nat := size.components.foldl (init := 0) fun all own => Nat.gcd all (Nat.gcd own.dx own.dy)

/-- How large the image is where nothing else says so (I-2). -/
def width (image : Image) : Nat := (image.size.area.over (divisor image.size) (divisor image.size)).width
def height (image : Image) : Nat := (image.size.area.over (divisor image.size) (divisor image.size)).height

/-- The sample of a channel for a point of an image of that size. A component whose samples stand further apart has the same one for several points
(B.2). -/
def sample (image : Image) (channel : ChannelPlane) (x y : Nat) : Int :=
  let m := divisor image.size
  let { component, width, height, values } := channel.plane
  let first := image.size.ofComponent component
  -- The point on the reference grid, and the last sample that isn't behind it.
  let at_ (first origin distance count i : Nat) : Nat := min ((max first ((origin + i) * m / distance)) - first) (count - 1)
  let column := at_ first.x0 (overUp image.size.xo m) component.dx width x
  let row := at_ first.y0 (overUp image.size.yo m) component.dy height y
  values[row * width + column]?.getD 0

end Image

/-- The channel that a mapping says (I.5.3.5). An index that the palette doesn't have is the nearest one that it has. -/
def mappedBy (header : FileHeader) (planes : Array Plane) (mapping : Mapping) : Except Stop Plane := do
  let some plane := planes[mapping.component]? | throw (.wrong ⟨0, .jpeg2000 "I.5.3.5"⟩)
  match mapping.column, header.palette with
  | none, _ => return plane
  | some _, none => throw (.wrong ⟨0, .jpeg2000 "I.5.3.4"⟩)
  | some column, some palette =>
    let some (bits, isSigned) := palette.columns[column]? | throw (.wrong ⟨0, .jpeg2000 "I.5.3.5"⟩)
    let own := palette.entries.map fun entry => entry[column]?.getD 0
    let value (index : Int) : Int := own[min index.toNat (own.size - 1)]?.getD 0
    return { plane with component := { plane.component with bits, isSigned }, values := plane.values.map value }

/-- The channels of a file: each component, or what the mapping makes of it (I.5.3.4, I.5.3.5). -/
def mapped (header : FileHeader) (planes : Array Plane) : Except Stop (Array Plane) := do
  match header.mappings with
  | none => return planes
  | some mappings => return (← mappings.mapM (mappedBy header planes)).toArray

/-- What each channel is (I.5.3.6). Without definitions they are the colors in their order. Several can be about one channel, which counts for each of
them, and one without a definition is for nothing. -/
def defined (header : FileHeader) (planes : Array Plane) : Except Stop (Array ChannelPlane) := do
  let some all := header.channels | return planes.mapIdx fun i plane => { index := i, plane, kind := 0, association := i + 1 }
  let own ← all.mapM fun own => do
    let some plane := planes[own.index]? | throw (.wrong ⟨0, .jpeg2000 "I.5.3.6"⟩)
    return ({ index := own.index, plane, kind := own.kind, association := own.association } : ChannelPlane)
  return own.toArray

/-- What else holds for the channels of an image, by their definitions and the space that the first color specification names (I.5.3.6, table I.10): the values of
opacity have no sign, and those of a color none in the spaces of T.800. No two channels are the same thing, and none is a color that the space doesn't have. No color has
opacity twice, be it of both kinds or once for itself and once with the image as a whole (I.5.3.6/45, 65). -/
def channelsAgree (channels : Array ChannelPlane) (colors : List ColorSpecification) : Bool :=
  let all := channels.toList.filter fun own => own.kind ≠ 65535 && own.association ≠ 65535
  let areOnce := (all.map fun own => (own.kind, own.association)).eraseDups.length = all.length
  let isOpacity (own : ChannelPlane) : Bool := own.kind = 1 || own.kind = 2
  let opaque_ := (all.filter isOpacity).map (·.association)
  let hasOne := opaque_.length ≤ 1 || (!opaque_.contains 0 && opaque_.eraseDups.length = opaque_.length)
  let count := match (colors.head?.map (·.method)) with
    | some (.enumerated 17) => some 1
    | some (.enumerated 16) | some (.enumerated 18) => some 3
    | _ => none
  areOnce && hasOne && all.all fun own =>
    let isSigned := own.plane.component.isSigned
    if isOpacity own then !isSigned else own.kind ≠ 0 || count.all fun count => !isSigned && 1 ≤ own.association && own.association ≤ count

/-- What the header of a file says of its components has to agree with its codestream (I.5.3.1, I.5.3.2). Where it doesn't, the codestream counts. -/
def agrees (header : FileHeader) (size : Size) : Bool :=
  let depths := size.components.toList.map fun own => (own.bits, own.isSigned)
  let said := match header.depths, header.depth with
    | some all, _ => all = depths
    | none, some own => depths.all (· = own)
    | none, none => false
  header.width = size.x - size.xo && header.height = size.y - size.yo && header.components = size.components.size && said

/-- An image from a file, or from a codestream by itself. -/
def readImage (data : ByteArray) (most : Nat) : Except Stop Image := do
  if !isFile data then
    let picture ← decode data most
    let channels := picture.planes.mapIdx fun i plane => { index := i, plane, association := i + 1 }
    return { size := picture.size, channels, faults := picture.faults }
  let (file, s) ← readFile { data, stop := data.size }
  let header := file.header.getD {}
  let (first, last) := file.codestream.getD (0, 0)
  let picture ← decode data most first (some last)
  let channels ← defined header (← mapped header picture.planes)
  let faults := (if agrees header picture.size then [] else [⟨first, .jpeg2000 "I.5.3.1"⟩]) ++
    if channelsAgree channels header.colors then [] else [⟨first, .jpeg2000 "I.5.3.6"⟩]
  return { size := picture.size, channels, colors := header.colors, isExtended := file.brand ≠ ownBrand, header := some header
           faults := s.faults.reverse ++ faults ++ picture.faults }

end Pdf.Jpeg2000
