import Pdf.Graphics.Image
import Pdf.Filter.Encode
import Pdf.Jpeg2000.Write

/-!
# Tests of JPXDecode (spec 070 FR7; ISO 32000-2, 7.4.9)

Images whose data are JPEG 2000 as their dictionaries and their data say it together: the space, the bits, what is a mask and how much of a color is there.
-/

namespace Pdf.JpxTest

open Filter Jpeg2000 Jpeg2000.Encode
open Gen (Kind)

/-- A place of a file with nothing else in it. -/
def place : Place := { version := ⟨2, 0⟩ }

def component : Component := { bits := 8, isSigned := false, dx := 1, dy := 1 }

/-- A codestream of whole planes, 4 by 2, on the reversible path. -/
def stream (components : List Component) (planes : List (List Int)) (more : Plan → Plan := id) : ByteArray :=
  let steps : Steps := .none #[18, 19, 19, 20]
  codestream (more {
    size := { x := 4, y := 2, xt := 4, yt := 2, components := components.toArray }, quantization := { guardBits := 2, steps }
    style := { coding := { levels := 1, xcb := 4, ycb := 4, isReversible := true } } }) (planes.map List.toArray).toArray

def header (count : Nat) (space : Nat) (depth : Option (Nat × Bool) := some (8, false)) : FileHeader :=
  { height := 2, width := 4, components := count, depth, colors := [⟨0, 0, .enumerated space⟩] }

/-- What `Image.readImage` gives of an image with these entries beside its size: its samples row by row, or why there are none. -/
def read (entries : Dictionary) (data : ByteArray) : Except Stop Image :=
  Image.readImage place [] ([("Width", .integer 4), ("Height", .integer 2), ("Filter", .name "JPXDecode")] ++ entries) data

def samplesOf (samples : Samples) : List (List Nat) :=
  (List.range samples.height).flatMap fun y => (List.range samples.width).map fun x => samples.at' x y

def shows (found : Except Stop Image) (bits : Nat) (samples : List (List Nat)) (space : ColorSpace → Bool) : Bool :=
  match found with
  | .ok image => image.samples.bits == bits && samplesOf image.samples == samples && space image.space
  | .error _ => false

def fails (found : Except Stop Image) : Bool := match found with | .error (.wrong fault) => fault.wrong = .image | _ => false

def isName (name : String) : ColorSpace → Bool
  | .gray => name = "gray"
  | .rgb => name = "rgb"
  | .cmyk => name = "cmyk"
  | .indexed .. => name = "indexed"
  | .icc .. => name = "icc"
  | _ => false

def gray : List Int := [0, 1, 2, 3, 250, 251, 252, 255]

/-- spec 070 FR7: the space of the dictionary comes before that of the data, and without one these say it: gray, red, green and blue, or luminance and two
differences of color, which become these; or a profile, or four inks. A number of bits in the dictionary says nothing, nor does `Decode` without a space. -/
def spaces_of_the_data : Bool :=
  let one := stream [component] [gray]
  let three := stream [component, component, component] [gray, gray.map (255 - ·), gray.map fun _ => 7]
  let four := stream [component, component, component, component] [gray, gray, gray, gray]
  let alone := gray.map fun value => [value.toNat]
  let mixed := gray.map fun value => [value.toNat, (255 - value).toNat, 7]
  -- Without colors of its own, luminance is all three.
  let ycc := stream [component, component, component] [gray, gray.map fun _ => 128, gray.map fun _ => 128]
  let icc : ByteArray := ⟨(Array.replicate 128 0).mapIdx fun i _ => ([(8, 4), (12, 'm'.toNat), (13, 'n'.toNat), (14, 't'.toNat), (15, 'r'.toNat), (16, 'R'.toNat),
    (17, 'G'.toNat), (18, 'B'.toNat), (19, ' '.toNat)].lookup i |>.getD 0).toUInt8⟩
  shows (read [] one) 8 alone (isName "gray") && shows (read [] three) 8 mixed (isName "rgb") && shows (read [] four) 8 (alone.map fun own => own ++ own ++ own ++ own)
      (isName "cmyk")
    && shows (read [] (file (header 1 17) [] one)) 8 alone (isName "gray") && shows (read [] (file (header 3 16) [] three)) 8 mixed (isName "rgb")
    && shows (read [] (file (header 3 18) [] ycc)) 8 (alone.map fun own => own ++ own ++ own) (isName "rgb")
    && shows (read [] (file (header 4 12) [] four)) 8 (alone.map fun own => own ++ own ++ own ++ own) (isName "cmyk")
    && shows (read [] (file { header 3 16 with colors := [⟨0, 0, .profile icc⟩] } [] three)) 8 mixed (isName "icc")
    -- A profile that no PDF can have is passed over, and so is a method that nobody knows.
    && shows (read [] (file { header 3 16 with colors := [⟨0, 0, .profile .empty⟩, ⟨0, 0, .other 9 .empty⟩] } [] three)) 8 mixed (isName "rgb")
    && shows (read [("ColorSpace", .name "DeviceRGB"), ("BitsPerComponent", .integer 1)] (file (header 3 18) [] three)) 8 mixed (isName "rgb")
    && (read [("Decode", .array [.integer 1, .integer 0])] one).toOption.map (·.decode) == some [(0, 1)]
    && (read [("Decode", .array [.integer 1, .integer 0]), ("ColorSpace", .name "DeviceGray")] one).toOption.map (·.decode) == some [(1, 0)]

#guard spaces_of_the_data

/-- spec 070 FR7: luminance with two differences of color is the same color with any number of bits (T.800, I.5.3.3). The middle, 0 and the most of 4 bits are 119, 0 and
255 of 255: red is 119 + 1.402 · 127, green 119 + 0.34413 · 128 - 0.71414 · 127 = 72.35, and blue 119 - 1.772 · 128. A difference of nothing is 128 of 255, which is
32,896 with 16 bits. -/
def luminance_has_any_number_of_bits : Bool :=
  let of (bits : Nat) (y cb cr : Int) :=
    let one (value : Int) : List Int := List.replicate 8 value
    let own := { component with bits }
    let data := stream [own, own, own] [one y, one cb, one cr] fun plan => { plan with quantization := { plan.quantization with steps := .none #[30, 31, 31, 31] } }
    read [] (file (header 3 18 (some (bits, false))) [] data)
  let all (color : List Nat) : List (List Nat) := List.replicate 8 color
  shows (of 8 127 0 255) 8 (all [255, 80, 0]) (isName "rgb") && shows (of 4 7 0 15) 8 (all [255, 72, 0]) (isName "rgb")
    && shows (of 2 1 0 3) 8 (all [255, 38, 0]) (isName "rgb") && shows (of 1 1 0 1) 8 (all [255, 208, 28]) (isName "rgb")
    && shows (of 8 77 128 128) 8 (all [77, 77, 77]) (isName "rgb") && shows (of 16 5000 32896 32896) 16 (all [5000, 5000, 5000]) (isName "rgb")

#guard luminance_has_any_number_of_bits

/-- spec 070 FR7: a file of JPX has the space with the highest precedence, and the least value of its approximation among several, and in one of JP2 the first one
counts. A space of JPX that is not built yet stops by its number. -/
def the_best_space_counts : Bool :=
  let three := stream [component, component, component] [gray, gray, gray]
  let whole := file { header 3 18 with colors := [⟨0, 0, .enumerated 18⟩, ⟨1, 2, .enumerated 18⟩, ⟨1, 1, .enumerated 16⟩] } [] three
  let own := gray.map fun value => [value.toNat, value.toNat, value.toNat]
  -- The brand of a file of JPX, in the second box.
  let extended : ByteArray := whole.extract 0 20 ++ ⟨#[0x6A, 0x70, 0x78, 0x20]⟩ ++ whole.extract 24 whole.size
  !shows (read [] whole) 8 own (isName "rgb") && shows (read [] extended) 8 own (isName "rgb")
    && (match read [] (file (header 3 14) [] three) with | .error (.unsupported what) => what == "the color space 14 of JPX (7.4.9)" | _ => false)

#guard the_best_space_counts

/-- spec 070 FR7: components can have any number of bits up to 38, each its own, and with a sign: a value stays what part of the largest one it was. -/
def bits_of_any_number : Bool :=
  let of (bits : Nat) (values : List Int) (isSigned : Bool := false) :=
    read [] (stream [{ component with bits, isSigned }] [values] fun plan => { plan with quantization := { plan.quantization with steps := .none #[30, 31, 31, 31] } })
  let small : List Int := [0, 1, 2, 3, 3, 2, 1, 0]
  shows (of 2 small) 2 (small.map fun value => [value.toNat]) (isName "gray")
    && shows (of 5 [0, 31, 1, 2, 16, 15, 30, 8]) 16 ([0, 31, 1, 2, 16, 15, 30, 8].map fun value => [(2 * value * 65535 + 31) / 62]) (isName "gray")
    && shows (of 12 [0, 4095, 1, 2, 2048, 7, 8, 9]) 16 ([0, 4095, 1, 2, 2048, 7, 8, 9].map fun value => [(2 * value * 65535 + 4095) / 8190]) (isName "gray")
    && shows (of 8 [-128, 127, 0, 1, -1, 5, 6, 7] true) 8 ([0, 255, 128, 129, 127, 133, 134, 135].map fun value => [value]) (isName "gray")
    && Filter.Jpx.depthFor [1, 4] == 4 && Filter.Jpx.depthFor [2, 8] == 8 && Filter.Jpx.depthFor [3, 8] == 16 && Filter.Jpx.depthFor [38] == 16
    && Filter.Jpx.depthFor [3] == 16 && Filter.Jpx.scaled 38 16 (2 ^ 38 - 1) == 65535

#guard bits_of_any_number

/-- spec 070 FR7: an index into the table of the dictionary keeps its number, whatever its bits are, and a component whose samples stand further apart fills the
image. An image that is a mask has one channel of one bit. -/
def indices_and_masks : Bool :=
  let table : Object := .array [.name "Indexed", .name "DeviceGray", .integer 7, .string ⟨#[0, 10, 20, 30, 40, 50, 60, 70]⟩]
  let small := stream [{ component with bits := 3 }] [[0, 1, 2, 3, 7, 6, 5, 4]]
  let half := stream [component, { component with dx := 2, dy := 2 }] [gray, [9, 77]]
  let bit := stream [{ component with bits := 1 }] [[0, 1, 1, 0, 1, 0, 0, 1]]
  let stencil (data : ByteArray) (more : Dictionary := []) :=
    Image.readStencil place ([("Width", .integer 4), ("Height", .integer 2), ("Filter", .name "JPXDecode"), ("ImageMask", .boolean true)] ++ more) data {}
  shows (read [("ColorSpace", table)] small) 4 ([0, 1, 2, 3, 7, 6, 5, 4].map fun value => [value]) (isName "indexed")
    && (read [("ColorSpace", .array [.name "DeviceN", .array [.name "All", .name "None"], .name "DeviceGray", .null])] half).toOption.isNone
    && ((Jpeg2000.readImage half 1000).toOption.map fun image => (Filter.Jpx.plain image (Filter.Jpx.colorsOf image)).data.toList) ==
      some [0, 9, 1, 9, 2, 77, 3, 77, 250, 9, 251, 9, 252, 77, 255, 77]
    && (stencil bit).toOption.map (fun own => (samplesOf own.samples, own.paintsOnes)) == some ([[0], [1], [1], [0], [1], [0], [0], [1]], false)
    && (stencil bit [("Decode", .array [.integer 1, .integer 0])]).toOption.map (·.paintsOnes) == some true
    && (stencil (stream [component] [gray])).toOption.isNone

#guard indices_and_masks

/-- spec 070 FR7: `SMaskInData` makes a soft mask of the channel that says how much is there, and `SMask` says nothing then; where the colors have it in them they were
mixed with black. There has to be exactly one, and for all colors. Where it is 0 the channel says nothing. -/
def masks_in_the_data : Bool :=
  let two := stream [component, component] [gray, [255, 0, 128, 1, 2, 3, 4, 5]]
  let of (channels : List Channel) := file { header 2 17 with channels := some channels } [] two
  let whole := of [⟨0, 0, 1⟩, ⟨1, 1, 0⟩]
  let alone := gray.map fun value => [value.toNat]
  let mask (found : Except Stop Image) (samples : List (List Nat)) (matte : Option (List Rat)) : Bool :=
    found.toOption.any fun image => image.soft.any fun soft => samplesOf soft.samples == samples && soft.matte == matte
  let own : List (List Nat) := [[255], [0], [128], [1], [2], [3], [4], [5]]
  let other : Object := .stream [("Type", .name "XObject"), ("Subtype", .name "Image"), ("Width", .integer 1), ("Height", .integer 1),
    ("ColorSpace", .name "DeviceGray"), ("BitsPerComponent", .integer 8)] ⟨#[9]⟩
  let three := stream [component, component, component] [gray, gray, gray]
  shows (read [] whole) 8 alone (isName "gray") && (read [] whole).toOption.any (·.soft.isNone)
    && mask (read [("SMaskInData", .integer 1), ("SMask", other)] whole) own none
    && mask (read [("SMaskInData", .integer 0), ("SMask", other)] whole) [[9]] none
    && mask (read [("SMaskInData", .integer 2)] (of [⟨0, 0, 1⟩, ⟨1, 2, 0⟩])) own (some [0])
    && mask (read [("SMaskInData", .integer 1)] (of [⟨0, 0, 1⟩, ⟨1, 1, 1⟩])) own none
    && fails (read [("SMaskInData", .integer 2)] whole) && fails (read [("SMaskInData", .integer 1)] (file (header 1 17) [] (stream [component] [gray])))
    && fails (read [("SMaskInData", .integer 1)] (file { header 3 17 with channels := some [⟨0, 0, 1⟩, ⟨1, 1, 0⟩, ⟨2, 1, 1⟩] } [] three))
    -- A channel that is neither a color nor opacity is for nothing here, and so is a color that a file says to be transparent.
    && shows (read [] (of [⟨0, 0, 1⟩, ⟨1, 65535, 65535⟩])) 8 alone (isName "gray")

#guard masks_in_the_data

/-- spec 070 FR7: the image is as large as its dictionary says, the filter is the last one, and other filters can stand before it. A stream of it by itself gives the
samples of its colors. -/
def the_filter_is_the_last_one : Bool :=
  let one := stream [component] [gray]
  let hex := Filter.Encode.asciiHex one
  let of (filters : Object) (data : ByteArray) (wide : Int := 4) := Image.readImage place []
    [("Width", .integer wide), ("Height", .integer 2), ("Filter", filters), ("ColorSpace", .name "DeviceGray")] data
  let alone := gray.map fun value => [value.toNat]
  shows (of (.array [.name "ASCIIHexDecode", .name "JPXDecode"]) hex) 8 alone (isName "gray") && fails (of (.name "JPXDecode") one 5)
    && fails (of (.array [.name "JPXDecode", .name "ASCIIHexDecode"]) one) && fails (of (.array [.name "JPXDecode", .name "JPXDecode"]) one)
    && (decoded place [("Filter", .name "JPXDecode")] one).toOption.map (·.toList) == some (gray.map fun value => value.toNat.toUInt8)
    && !Image.isForInline "JPXDecode"
    -- As many colors as the space of the dictionary has (0x37b5d18b), and a table for 256 of them at most (0x69b8f822).
    && fails (read [("ColorSpace", .name "DeviceRGB")] one) && (read [("ColorSpace", .array [.name "Indexed", .name "DeviceGray", .integer 256,
      .string ⟨.replicate 257 0⟩])] one).toOption.isNone

#guard the_filter_is_the_last_one

end Pdf.JpxTest
