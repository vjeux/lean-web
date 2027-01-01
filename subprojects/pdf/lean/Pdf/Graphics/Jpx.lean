import Pdf.Graphics.JpxSpace

/-!
# Images whose data are JPEG 2000 (ISO 32000-2, 7.4.9; table 87)

The dictionary of such an image leaves out what its data say. Here both become the dictionary and the data of an image that says it, so that nothing else
has to know of this filter.
-/

namespace Pdf

namespace Filter.Jpx

open Jpeg2000 (ChannelPlane ColorSpecification)

/-- What the data of an image say of its colors: their space as a PDF has it, what the least and the largest sample of each component stand for where that isn't the usual thing,
and the samples. -/
structure Colored where
  space : Object
  decode : Option (List Rat) := none
  samples : Plain
deriving Inhabited

/-- What a color specification makes of an image (0xfd726d54, 0x99422282, 0x3ddf8422, 0xf96c583a, 0xe0b4d2f2), if it is of a space with as many colors that somebody knows. Those
with numbers are the ones of T.800 (table I.10), CMYK (0x1ac61a48), and those that the baseline of JPX adds (0x0c6d9178; T.801, M.9.2.4) but for CIEJab (0xed2f6479). In a file of
JPX samples can have a sign, and 0 is no light then (T.801, M.11.7.2). -/
def colored? (image : Jpeg2000.Image) (colors : List ChannelPlane) (own : ColorSpecification) : Except Stop (Option Colored) :=
  let count := colors.length
  let plainly (size : Nat) (space : Object) : Option Colored :=
    if count = size then some { space, samples := plain image (if image.isExtended then colors.map withoutSign else colors) } else none
  let anew (of : List Int → List Rat) : Option Colored :=
    if count = 3 then some { space := .name "DeviceRGB", samples := remade image colors (depthFor (colors.map (·.plane.component.bits)) 8) of } else none
  let byProfile (size : Nat) (icc : ByteArray) : Option Colored := plainly size (.array [.name "ICCBased", .stream [("N", .integer size)] icc])
  match own.method with
  | .enumerated 12 => .ok (plainly 4 (.name "DeviceCMYK"))
  | .enumerated 16 => .ok (plainly 3 (.name "DeviceRGB"))
  | .enumerated 17 => .ok (plainly 1 (.name "DeviceGray"))
  | .enumerated 18 => .ok (anew (ofYcc colors))
  | .enumerated 20 => .ok (anew (ofExtendedRgb colors))
  | .enumerated 21 => .ok (rommProfile?.bind (byProfile 3))
  | .enumerated 24 => .ok (anew (ofExtendedYcc colors))
  | .lab code => do
    if count ≠ 3 then return none
    let (space, decode) ← labSpace? code colors
    return some { space, decode := some decode, samples := plain image colors }
  -- Any profile for what comes in, which a file of JPX can have (T.801, M.11.7.3.2), stands as a restricted one does.
  | .profile icc | .other 3 icc => .ok ((ColorSpace.iccComponents? icc).bind (byProfile · icc))
  | .enumerated _ | .other _ _ => .ok none

/-- The colors of an image by its data. A file of JPX has the specification with the highest precedence, and of several with that the one with the least value of its
approximation (0x071af08b, 0x861ebc3f); in one of JP2 these say nothing, and the first one counts (T.800, I.5.3.3). One that can't be used is passed over
(0xe8917387), and without any the space is that of a device with as many components (0xe37675df). -/
def coloredBy (image : Jpeg2000.Image) (colors : List ChannelPlane) : Except Stop Colored := do
  let isBefore (a b : ColorSpecification) : Bool :=
    b.precedence < a.precedence || (a.precedence = b.precedence && a.approximation ≤ b.approximation)
  let found ← (if image.isExtended then image.colors.mergeSort isBefore else image.colors).foldlM (init := none) fun found own => match found with
    | some found => .ok (some found)
    | none => colored? image colors own
  let device (name : String) : Colored := { space := .name name, samples := plain image colors }
  match found, colors.length with
  | some found, _ => return found
  | none, 1 => return device "DeviceGray"
  | none, 3 => return device "DeviceRGB"
  | none, 4 => return device "DeviceCMYK"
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
  let image ← Jpeg2000.readAnyImage (← undoAll place limits filters.dropLast data) limits.data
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
      let own ← coloredBy image colors
      let decode := own.decode.toList.map fun all => ("Decode", Object.array (all.map .real))
      pure (("ColorSpace", own.space) :: decode ++ left.filter (·.1 != "Decode"), own.samples)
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
