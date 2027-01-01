import Pdf.Jpeg2000.Layers

/-!
# The samples that JPXDecode gives (ISO 32000-2, 7.4.9)

JPEG 2000 has what a PDF says beside the data of other images: how large the image is, how many bits a sample has, which channels are colors, and one that
says how much of them is there. Here its channels become samples as a PDF has them.
-/

namespace Pdf.Filter.Jpx

open Jpeg2000 (ChannelPlane)

/-- The numbers of bits that an image can have in a PDF (table 87, 0xc252828f). -/
def depths : List Nat := [1, 2, 4, 8, 16]

/-- How many bits the samples get, which is left to whoever decodes them (table 87, 0xfa6ffa7a). The components can have 1 to 38 bits, and each its own
number of them (0x9fd89139). A value stays exactly what part of the largest one it was where its bits divide these, and else it is the nearest one. -/
def depthFor (all : List Nat) (least : Nat := 1) : Nat :=
  (depths.find? fun depth => least ≤ depth && all.all fun bits => bits ≠ 0 && depth % bits = 0).getD 16

/-- A value out of `2 ^ bits` as one out of `2 ^ depth`. -/
def scaled (bits depth value : Nat) : Nat := (2 * value * (2 ^ depth - 1) + (2 ^ bits - 1)) / (2 * (2 ^ bits - 1))

/-- spec 070 FR7: a value stays what part of the largest one it was where one number of bits divides the other. -/
theorem scaled_is_exact : ∀ depth ∈ depths, ∀ bits ∈ depths, depth % bits = 0 → (2 ^ depth - 1) % (2 ^ bits - 1) = 0 := by decide +kernel

/-- The sample of a channel at a place of the image, from 0 on: one with a sign is moved up by as much as it can be below 0. -/
def valueAt (image : Jpeg2000.Image) (channel : ChannelPlane) (x y : Nat) : Nat :=
  let { bits, isSigned, .. } := channel.plane.component
  (image.sample channel x y + if isSigned then 2 ^ (bits - 1) else 0).toNat

/-- Values as the samples of an image stand in a PDF (8.9.3): row by row, each beginning with a new byte, and in it those of a point next to each other. -/
def packed (width height components depth : Nat) (value : (x y c : Nat) → Nat) : ByteArray :=
  height.fold (init := ByteArray.emptyWithCapacity (height * ((width * components * depth + 7) / 8))) fun y _ out =>
    let (out, rest, count) := width.fold (init := (out, 0, 0)) fun x _ state =>
      components.fold (init := state) fun c _ (out, rest, count) =>
        let own := value x y c
        if depth = 16 then ((out.push (own / 256).toUInt8).push own.toUInt8, 0, 0)
        else
          let rest := rest * 2 ^ depth + own
          if count + depth = 8 then (out.push rest.toUInt8, 0, 0) else (out, rest, count + depth)
    if count = 0 then out else out.push (rest * 2 ^ (8 - count)).toUInt8

/-- The channels that are colors, in the order of these (0x713b66ae, 0xabe9d96d, 0xe4464d07). -/
def colorsOf (image : Jpeg2000.Image) : List ChannelPlane :=
  (image.channels.toList.filter fun own => own.kind = 0 && own.association ≠ 65535).mergeSort fun a b => a.association ≤ b.association

/-- What an image is without its filter. -/
structure Plain where
  width : Nat
  height : Nat
  components : Nat
  bits : Nat
  data : ByteArray
deriving Inhabited

/-- Some channels as the samples of an image, each of `least` bits or more. An index into a table keeps its number. -/
def plain (image : Jpeg2000.Image) (channels : List ChannelPlane) (areIndices : Bool := false) (least : Nat := 1) : Plain :=
  let (width, height) := (image.width, image.height)
  let bitsOf (own : ChannelPlane) : Nat := own.plane.component.bits
  let bits := if areIndices then (depths.find? fun depth => channels.all fun own => bitsOf own ≤ depth).getD 16 else depthFor (channels.map bitsOf) least
  let own := channels.toArray
  { width, height, components := channels.length, bits
    data := packed width height channels.length bits fun x y c =>
      let channel := own[c]?.getD default
      let value := valueAt image channel x y
      if areIndices || bitsOf channel = bits then value else scaled (bitsOf channel) bits value }

/-- The filter by itself: the colors of the image that the data are, without anything that the data say of them. -/
def undo (data : ByteArray) (most : Nat) : Except Stop ByteArray := do
  let image ← Jpeg2000.readAnyImage data most
  return (plain image (colorsOf image)).data

end Pdf.Filter.Jpx
