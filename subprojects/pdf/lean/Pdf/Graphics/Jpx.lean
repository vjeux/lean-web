import Pdf.Filter.Jpx
import Pdf.Graphics.Color

/-!
# Images whose data are JPEG 2000 (ISO 32000-2, 7.4.9; table 87)

The dictionary of such an image leaves out what its data say. Here both become the dictionary and the data of an image that says it, so that nothing else
has to know of this filter.
-/

namespace Pdf

namespace Filter.Jpx

open Jpeg2000 (ChannelPlane ColorSpecification)

/-- The factors by which luminance and the two differences of color become red, green and blue: those of T.800, G.3.2, which G.3.1 calls that transform. Whatever its
bits are, a value stands for that part of 255 which it is of its largest one (I.5.3.3, equation for unsigned values; table I.10), and there a difference of nothing is
128, as for a component of 8 bits (G.1.2; `docs/open-points.md`). -/
def ofYcc (y cb cr most : Nat) : List Nat :=
  let half : Rat := 128 * (most : Rat) / 255
  let (b, r) := ((cb : Rat) - half, (cr : Rat) - half)
  Jpeg2000.Gen.inverseComponents.map fun (own, first, second) =>
    min most ((own * (y : Rat) + first * b + second * r + 1 / 2).floor.toNat)

/-- An image in one of the spaces of T.800 with luminance (sYCC, I.5.3.3), as red, green and blue. Its samples have 8 bits or 16: with fewer the colors
would not be where they are. -/
def unmixed (image : Jpeg2000.Image) (colors : List ChannelPlane) : Plain :=
  let own := plain image colors (least := 8)
  let isWide := own.bits = 16
  let at_ (i : Nat) : Nat := if isWide then 256 * (own.data[2 * i]?.getD 0).toNat + (own.data[2 * i + 1]?.getD 0).toNat else (own.data[i]?.getD 0).toNat
  let data := (own.width * own.height).fold (init := ByteArray.emptyWithCapacity own.data.size) fun i _ out =>
    (ofYcc (at_ (3 * i)) (at_ (3 * i + 1)) (at_ (3 * i + 2)) (2 ^ own.bits - 1)).foldl (init := out) fun out value =>
      if isWide then (out.push (value / 256).toUInt8).push value.toUInt8 else out.push value.toUInt8
  { own with data }

/-- A color space that the data say, as a PDF would (0xfd726d54, 0x99422282, 0x3ddf8422, 0xe0b4d2f2), and whether its colors have to be turned into red,
green and blue first. The spaces with numbers are those of T.800 (table I.10) and CMYK (0x1ac61a48). The others of JPX are in ITU-T T.801. -/
def spaceOf? (components : Nat) (own : ColorSpecification) : Except Stop (Option (Object × Bool)) :=
  let device (count : Nat) (name : String) (isMixed : Bool := false) : Option (Object × Bool) :=
    if components = count then some (.name name, isMixed) else none
  match own.method with
  | .enumerated 12 => .ok (device 4 "DeviceCMYK")
  | .enumerated 16 => .ok (device 3 "DeviceRGB")
  | .enumerated 17 => .ok (device 1 "DeviceGray")
  | .enumerated 18 => .ok (device 3 "DeviceRGB" true)
  | .enumerated number => .error (.unsupported s!"the color space {number} of JPX (7.4.9)")
  | .profile icc =>
    .ok <| if ColorSpace.iccComponents? icc = some components then
      some (.array [.name "ICCBased", .stream [("N", .integer components)] icc], false) else none
  | .other _ _ => .ok none

/-- The color space of the data. A file of JPX has the one with the highest precedence, and of several with that the one with the least value of its
approximation (0x071af08b, 0x861ebc3f); in one of JP2 these say nothing, and the first one counts (T.800, I.5.3.3). One that can't be used is passed over
(0xe8917387), and without any it is that of a device with as many components (0xe37675df). -/
def spaceOf (components : Nat) (image : Jpeg2000.Image) : Except Stop (Object × Bool) := do
  let isBefore (a b : ColorSpecification) : Bool :=
    b.precedence < a.precedence || (a.precedence = b.precedence && a.approximation ≤ b.approximation)
  let found ← (if image.isExtended then image.colors.mergeSort isBefore else image.colors).foldlM (init := none) fun found own => match found with
    | some found => .ok (some found)
    | none => spaceOf? components own
  match found, components with
  | some found, _ => return found
  | none, 1 => return (.name "DeviceGray", false)
  | none, 3 => return (.name "DeviceRGB", false)
  | none, 4 => return (.name "DeviceCMYK", false)
  | none, _ => throw (.wrong ⟨0, .image⟩)

/-- The channel that says how much of the colors is there, whether they have that in them already or not (0x1544a2e1, 0xd09d8a6b): there is only one, and it is about
all of them (0x94c94b26, 0xf70453e4, 0x4902a76f, 0xa99c268a). -/
def opacityOf (image : Jpeg2000.Image) (kind : Nat) (colors : List ChannelPlane) : Except Stop ChannelPlane := do
  let own := image.channels.toList.filter fun own => own.kind = 1 || own.kind = 2
  let some first := own.head? | throw (.wrong ⟨0, .image⟩)
  let isOne := own.all fun other => other.index = first.index && other.kind = kind
  let isForAll := own.any (·.association = 0) || colors.all fun color => own.any (·.association = color.association)
  if isOne && isForAll then return first else throw (.wrong ⟨0, .image⟩)

/-- The dictionary and the data of an image without this filter (0x98435dc6), and how many colors these data have, if they were JPEG 2000. It has to be as large
as its dictionary says (0x262ee4be), and its data are a whole file, wherever that is (0xad9071bc). The space of the
dictionary comes before that of the data (0xe398818f, 0x4f1d9c74; table 87: 0x56ad551d, 0x7366cce8, 0x966b9bc2), `BitsPerComponent` says nothing
(0x100a4c78), and `Decode` nothing without a space of the dictionary, but for a mask (0x577101c6; table 87, 0x04c3ca5e), which has one channel of one bit
(0x4f3ed128). A color that stands for nothing by the data is ignored (0xb3f4d729). `SMaskInData` says whether the channel for how much is there becomes a
soft mask (table 87: 0x71ab17f9, 0x2605c893, 0x35086289, 0xb6278921, 0x89d364e4, 0xf89ba782, 0x54699844), and if the colors have it in them already they
were mixed with black (0x16429434; T.800, I.5.3.6). -/
def withoutFilter (place : Place) (entries : Dictionary) (data : ByteArray) (limits : Limits) : Except Stop (Dictionary × ByteArray × Option Nat) := do
  let filters ← ofStream place entries
  if !filters.any (·.1 == "JPXDecode") then return (entries, data, none)
  let wrong : Stop := .wrong ⟨0, .image⟩
  -- Nothing comes behind this filter, for what it gives is an image.
  if (filters.getLast?.map (·.1)) != some "JPXDecode" || (filters.dropLast.any (·.1 == "JPXDecode")) then throw wrong
  let image ← Jpeg2000.readImage (← undoAll place limits filters.dropLast data) limits.data
  let get := Gen.Image.get place entries
  let colors := colorsOf image
  if get Gen.Image.Width != some (.integer image.width) || get Gen.Image.Height != some (.integer image.height) then throw wrong
  let left := entries.filter fun (key, _) => !["Filter", "DecodeParms", "BitsPerComponent", "SMaskInData"].contains key
  if get Gen.Image.ImageMask == some (.boolean true) then
    let own := plain image colors
    if own.components ≠ 1 || colors.any (·.plane.component.bits ≠ 1) then throw wrong
    return (("BitsPerComponent", .integer 1) :: left, own.data, some 1)
  let isIndexed := match (get Gen.Image.ColorSpace).map place.follow with
    | some (.array (name :: _)) => place.follow name == .name "Indexed"
    | _ => false
  let own := plain image colors isIndexed
  let (left, own) ← match get Gen.Image.ColorSpace with
    | some _ => pure (left, own)
    | none => do
      let (space, isMixed) ← spaceOf colors.length image
      pure (("ColorSpace", space) :: left.filter (·.1 != "Decode"), if isMixed then unmixed image colors else own)
  let left ← match get Gen.Image.SMaskInData with
    | some (.integer 0) | none => pure left
    | some (.integer kind) => do
      let mask := plain image [← opacityOf image kind.toNat colors]
      let matte := if kind = 2 then [("Matte", .array (List.replicate colors.length (.integer 0)))] else []
      let own : Dictionary := [("Type", .name "XObject"), ("Subtype", .name "Image"), ("Width", .integer mask.width), ("Height", .integer mask.height),
        ("ColorSpace", .name "DeviceGray"), ("BitsPerComponent", .integer mask.bits)] ++ matte
      pure (("SMask", .stream own mask.data) :: left.filter (·.1 != "SMask"))
    | some _ => throw wrong
  return (("BitsPerComponent", .integer own.bits) :: left, own.data, some colors.length)

end Filter.Jpx

end Pdf
