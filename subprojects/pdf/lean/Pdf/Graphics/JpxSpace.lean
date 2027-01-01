import Pdf.Filter.Jpx
import Pdf.Graphics.Color
import Raster.CodePoints
import Raster.Color.Icc.Transform

/-!
# The color spaces of JPX as those of a PDF (ISO 32000-2, 7.4.9; ITU-T T.801, M.9.2.4, M.11.7)

An image in JPEG 2000 whose dictionary names no space has the one that its data say. That is one of T.800's, or one that the baseline of JPX adds: CIELAB, ROMM RGB, and sRGB
and its luminance with room for more colors than a screen has. Each becomes a space that a PDF can have, and where that isn't enough, its samples become others.
-/

namespace Pdf.Filter.Jpx

open Jpeg2000 (ChannelPlane ColorSpecification LabCode)

/-! ## What a sample stands for (T.800, I.5.3.3; T.801, M.11.7.2) -/

/-- The largest value that the samples of a channel can have (T.801, table M.24bis). -/
def largestOf (channel : ChannelPlane) : Nat :=
  let { bits, isSigned, .. } := channel.plane.component
  2 ^ (if isSigned then bits - 1 else bits) - 1

/-- The number of a space for a sample, by the number that the largest sample has, `most`, and by that for no light or for no color, `zero`, where the samples have a sign. Without
one the least sample has the least number, which is 0 here. -/
def numberOf (channel : ChannelPlane) (zero most : Rat) (value : Int) : Rat :=
  if channel.plane.component.isSigned then zero + (most - zero) * (value : Rat) / largestOf channel else most * (value : Rat) / largestOf channel

/-- A channel without a sign: a sample of no light is 0, and below that there is nothing. -/
def withoutSign (own : ChannelPlane) : ChannelPlane :=
  let { component, values, .. } := own.plane
  if component.isSigned then
    { own with plane := { own.plane with component := { component with bits := component.bits - 1, isSigned := false }, values := values.map (max 0 ·) } }
  else own

/-! ## Colors that are made anew -/

/-- sYCC as sRGB (T.800, I.5.3.3): the factors by which luminance and two differences of color become red, green and blue are those of T.800, G.3.2, which G.3.1 calls that transform.
Whatever its bits are, a value stands for that part of 255 which it is of its largest one (I.5.3.3, equation for unsigned values; table I.10), and there a difference of nothing is
128, as for a component of 8 bits (G.1.2; `docs/open-points.md`), and with a sign it is 0 (T.801, M.11.7.2). -/
def ofYcc (channels : List ChannelPlane) (values : List Int) : List Rat :=
  match channels, values with
  | [cy, cb, cr], [y, b, r] =>
    let (y, b, r) := (numberOf cy 0 255 y, numberOf cb 128 255 b - 128, numberOf cr 128 255 r - 128)
    Jpeg2000.Gen.inverseComponents.map fun (own, first, second) => (own * y + first * b + second * r) / 255
  | _, _ => []

/-- Where no light is among the numbers of e-sRGB with so many bits (PIMA 7667:2001, 4.4.3, equation 4): a part below it is for colors that no light of the three can make. -/
def zeroOfExtended (bits : Nat) : Rat := 2 ^ bits / 4 + 2 ^ bits / 8

/-- e-sRGB as sRGB (PIMA 7667:2001, A.3): what sRGB can't show is the nearest thing that it can, channel by channel. Its numbers have 10, 12 or 16 bits (4.1). -/
def ofExtendedRgb (channels : List ChannelPlane) (values : List Int) : List Rat :=
  (channels.zip values).map fun (channel, value) =>
    let bits := channel.plane.component.bits
    (numberOf channel (zeroOfExtended bits) (2 ^ bits - 1 : Nat) value - zeroOfExtended bits) / (255 * 2 ^ bits / 512)

/-- e-sYCC as sRGB (PIMA 7667:2001, annex B): a difference of color has half as many numbers as in sYCC, and the largest ones that it has stand for twice as much. The factors are
those that undo equation B3, whose digits equation B9 rounds. -/
def ofExtendedYcc (channels : List ChannelPlane) (values : List Int) : List Rat :=
  match channels, values with
  | [cy, cb, cr], [y, b, r] =>
    let difference (own : ChannelPlane) (value : Int) : Rat :=
      let bits := own.plane.component.bits
      let zero : Rat := (2 ^ bits / 2 : Rat) / (2 ^ bits - 1 : Nat)
      numberOf own zero 1 value - zero
    let y := numberOf cy 0 1 y
    let (red, blue) := (y + 2804 / 1000 * difference cr r, y + 3544 / 1000 * difference cb b)
    [red, (y - 299 / 1000 * red - 114 / 1000 * blue) / (587 / 1000), blue]
  | _, _ => []

/-- An image whose colors are made anew at each point, as parts of 1. -/
def remade (image : Jpeg2000.Image) (channels : List ChannelPlane) (bits : Nat) (of : List Int → List Rat) : Plain :=
  let (width, height) := (image.width, image.height)
  let most : Rat := (2 ^ bits - 1 : Nat)
  let data := height.fold (init := ByteArray.emptyWithCapacity (width * height * 3 * bits / 8)) fun y _ out => width.fold (init := out) fun x _ out =>
    (of (channels.map fun channel => image.sample channel x y)).foldl (init := out) fun out part =>
      let value := (max 0 (min most (part * most)) + 1 / 2).floor.toNat
      if bits = 16 then (out.push (value / 256).toUInt8).push value.toUInt8 else out.push value.toUInt8
  { width, height, components := 3, bits, data }

/-! ## CIELAB (T.801, M.11.7.4.1) -/

/-- The white of an illuminant (T.801, table M.29), if a text that we have says it: that of D50 is in ITU-T T.4 (E.6.4, E.6.7), and those of D65 and of C are in ITU-T H.273
(table 2). -/
def whiteOf? (illuminant : Nat) : Option Xyz :=
  let of (c : Raster.Chromaticity) : Xyz := let (x, y, z) := Raster.Primaries.pointOf c; ⟨x / y, 1, z / y⟩
  match (Jpeg2000.Gen.illuminants.find? (·.2 = illuminant)).map (·.1) with
  | some "D50" => some ⟨96422 / 100000, 1, 82521 / 100000⟩
  | some "D65" => some (of Raster.d65)
  | some "SC" => some (of Raster.illuminantC)
  | _ => none

/-- The illuminant that counts where none is said (T.4, E.6.4): D50. -/
def usualIlluminant : Nat := 0x00443530

/-- The ranges and offsets where none are said: 100, 170 and 200, and offsets by the bits of each channel, or none for one with a sign (table M.29bis). -/
def usualCode (channels : List ChannelPlane) : List (Rat × Rat) :=
  ([(100, 0), (170, 1 / 2), (200, 3 / 8)] : List (Rat × Rat)).zip channels |>.map fun ((range, part), channel) =>
    let { bits, isSigned, .. } := channel.plane.component
    (range, if isSigned then 0 else part * 2 ^ bits)

/-- What the least and the largest sample of a channel stand for, by its range and its offset (equation M-18). -/
def labRange (channel : ChannelPlane) (range offset : Rat) : Rat × Rat :=
  let { bits, isSigned, .. } := channel.plane.component
  let most := largestOf channel
  -- The power of two that isn't below the largest value.
  let power : Nat := if most ≤ 1 then 0 else (most - 1).log2 + 1
  let of (value : Int) : Rat := ((value : Rat) - 2 ^ power / 2 ^ bits * offset) * range / most
  (of (if isSigned then -(2 : Int) ^ (bits - 1) else 0), of most)

/-- A space for CIELAB as a PDF has it, and what the samples of its three channels stand for. -/
def labSpace? (code : Option LabCode) (channels : List ChannelPlane) : Except Stop (Object × List Rat) := do
  let illuminant := (code.map (·.illuminant)).getD usualIlluminant
  let some white := whiteOf? illuminant | throw (.unsupported s!"CIELAB under the illuminant {illuminant} (ITU-T T.801, table M.29)")
  let numbers : List (Rat × Rat) := match code with
    | some own => [own.l, own.a, own.b].map fun (range, offset) => ((range : Rat), (offset : Rat))
    | none => usualCode channels
  let ranges := (channels.zip numbers).map fun (channel, range, offset) => labRange channel range offset
  let list (all : List (Rat × Rat)) : List Object := all.flatMap fun (least, most) => [.real least, .real most]
  return (.array [.name "Lab", .dictionary [("WhitePoint", .array [.real white.x, .real white.y, .real white.z]), ("Range", .array (list (ranges.drop 1)))]],
    ranges.flatMap fun (least, most) => [least, most])

/-! ## ROMM RGB (T.801, table M.25; CSS Color 4 §10.7) -/

/-- The three lights of ROMM RGB and its white, which is D50 ("0.734699 0.265301", "0.159597 0.840403", "0.036598 0.000105"; CSS Color 4 §10.7). -/
def rommPrimaries : Raster.Primaries := {
  red := ⟨734699 / 1000000, 265301 / 1000000⟩, green := ⟨159597 / 1000000, 840403 / 1000000⟩, blue := ⟨36598 / 1000000, 105 / 1000000⟩
  white := ⟨3457 / 10000, 3585 / 10000⟩ }

/-- A profile of a space with three lights (ICC.1:2022, 7.2, 7.3, 8.4.3, 10.18, 10.31): `columns` has what each of them gives, and the curve of all three is a line up to a number,
and behind that a power. -/
def profileOf (columns : Raster.Matrix3) (power slope until_ : Rat) : ByteArray :=
  let word (n : Nat) : ByteArray := Raster.bigEndianBytes 4 n
  let fixed (x : Rat) : ByteArray := word ((x * 65536 + 1 / 2).floor % 2 ^ 32).toNat
  let point (own : Rat × Rat × Rat) : ByteArray := "XYZ ".toUTF8 ++ word 0 ++ fixed own.1 ++ fixed own.2.1 ++ fixed own.2.2
  -- The kind 3: `(a x + b) ^ g` from `d` on, and below that `c x`.
  let curve : ByteArray := [power, 1, 0, slope, until_].foldl (init := "para".toUTF8 ++ word 0 ++ word (3 * 65536)) fun all own => all ++ fixed own
  let text (own : String) : ByteArray := "mluc".toUTF8 ++ word 0 ++ word 1 ++ word 12 ++ "enUS".toUTF8 ++ word (2 * own.length) ++ word 28 ++
    own.toList.foldl (init := .empty) fun all c => (all.push 0).push c.toNat.toUInt8
  let light := Raster.Icc.white
  let (red, green, blue) := columns.flipped.rows
  let tags : List (String × ByteArray) := [("desc", text "ROMM"), ("cprt", text "None"), ("wtpt", point light), ("rXYZ", point red), ("gXYZ", point green), ("bXYZ", point blue),
    ("rTRC", curve), ("gTRC", curve), ("bTRC", curve)]
  let first := 132 + 12 * tags.length
  let (table, body) := tags.foldl (init := (ByteArray.empty, ByteArray.empty)) fun (table, body) (name, own) =>
    (table ++ name.toUTF8 ++ word (first + body.size) ++ word own.size, body ++ own ++ ⟨.replicate ((4 - own.size % 4) % 4) 0⟩)
  let zeros (count : Nat) : ByteArray := ⟨.replicate count 0⟩
  word (first + body.size) ++ zeros 4 ++ word 0x04400000 ++ "mntrRGB XYZ ".toUTF8 ++ zeros 12 ++ "acsp".toUTF8 ++ zeros 28 ++ fixed light.1 ++ fixed light.2.1 ++ fixed light.2.2 ++
    zeros 48 ++ word tags.length ++ table ++ body

/-- ROMM RGB as a profile: a power of 1.8, and near black a line whose slope is 1/16 ("const E = 16/512", CSS Color 4 §10.7). Its white is that of all profiles. -/
def rommProfile? : Option ByteArray := do
  let (x, y, z) := Raster.Icc.white
  let adapted ← Raster.Primaries.adapted? rommPrimaries.white ⟨x / (x + y + z), y / (x + y + z)⟩
  return profileOf (adapted.times (← rommPrimaries.toXyz?)) (18 / 10) (1 / 16) (1 / 32)

end Pdf.Filter.Jpx
