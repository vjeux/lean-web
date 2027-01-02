import Images.Bmp.Browser.Page
import Images.Bmp.Check
import Images.Bmp.Encode
import Images.Gen.Bmp.Examples
import Images.Ico.File
import Images.Jpeg.Encode
import Images.PngFilesTest

/-!
# Bitmaps, icons and cursors, made and read again (spec 066 FR6)

The file and the compressed pixels that Microsoft's pages show, bitmaps by many plans, files that break a rule, and icon files with bitmaps and PNG files.
-/

namespace Images.BmpTest

open Images.Bmp
open Images.Gen.Bmp

/-- spec 066 FR6: compressed pixels mean what the page on bitmap compression says of its two examples, step by step, and an end that is missing is told. -/
def examples_expand_as_shown : Bool :=
  let of (depth : Depth) (data : ByteArray) := steps depth data (data.size + 1) 0 #[]
  of .eight rle8 = (rle8Expanded.toArray, true) && of .four rle4 = (rle4Expanded.toArray, true) && of .eight (rle8.extract 0 8) = (#[.pixels [4, 4, 4], .pixels [6, 6, 6, 6, 6]], false) &&
    of .eight ⟨#[2, 9, 0, 2, 1]⟩ = (#[.pixels [9, 9]], false)
#guard examples_expand_as_shown

/-- spec 066 FR6: the file that the page on bitmap storage shows: 32 by 32 pixels with 4 bits, of which the first in the file is the lowest one on the left. -/
def redbrick_is_read : Bool := match read redbrick with
  | .error _ => false
  | .ok b =>
    b.width = 32 && b.height = 32 && b.header.bitCount = 4 && b.table.size = 16 && b.table[1]! = ⟨0, 0, 128, 0⟩ && b.table[9]! = ⟨0, 0, 255, 0⟩ && b.bits.size = 512 && (problems redbrick).toOption = some [] &&
      b.color? 0 31 = some (Bmp.colorOf ⟨0, 0, 0, 0⟩) && (b.picture.toOption.map fun p => (p.pixels[32 * 29 + 4]!, p.pixels[32 * 29 + 5]!, p.pixels[32 * 29 + 7]!)) = some (0xff000000, 0xff800000, 0xffff0000)
#guard redbrick_is_read

/-- spec 066 FR6: a row has as many bytes as the formula of the page on `BITMAPINFOHEADER` says, for widths up to 70 and beyond 2^31 bits, and all rows so many times as many. -/
def rows_have_their_sizes : Bool :=
  let of (width bits : Nat) : Bool := (stride (.ofNat 64 width) (.ofNat 64 bits)).toNat = strideOf width bits
  bitCounts.all (fun bits => (List.range 70).all (of · bits) && of (2 ^ 31 - 1) bits) && biSizeImage (-7) 12 = 84 && biSizeImage 7 12 = 84
#guard rows_have_their_sizes

/-- spec 066 FR6: the page on bitmap storage says which bytes of its file are which structure. The sizes of these say the same, but for the end of the second one and the beginning of the third, which are by 1 too large there
(`docs/spec-issues/bitmap-slips.md`). -/
def redbrick_has_its_places : Bool :=
  let (file, info, table) := (BITMAPFILEHEADER.size, BITMAPINFOHEADER.size, 16 * RGBQUAD.size)
  redbrickPlaces.map (·.2) = [(0, file - 1), (file, file + info - 1 + 1), (file + info + 1, file + info + table - 1), (file + info + table, redbrick.size - 1)]
#guard redbrick_has_its_places

/-- A picture with few colors, runs of them, and pixels that change. With two colors each number is 0 or 255, which any number of bits can say. -/
def picture (width height colors : Nat) : Picture :=
  { width, height, pixels := .ofFn fun i : Fin (width * height) =>
    let (x, y) := (i.val % width, i.val / width)
    let k := (if y % 3 = 0 then x / 5 else x * y + x) % colors
    0xff000000 ||| (if k % 2 = 1 then 0x00ff0000 else 0) ||| (if k / 2 % 2 = 1 then 0x0000ff00 else 0) ||| (if colors = 2 then k * 255 else k * 85 % 256).toUInt32 }

/-- Whether a picture comes back from its file by a plan. -/
def returns (p : Picture) (plan : Plan) : Bool := match p.file? plan with
  | some data => (Bmp.picture data).toOption = some p && (problems data).toOption = some []
  | none => false

/-- spec 066 FR6: a picture comes back from every header, with a table of 2, 16 and 256 colors, with a color in each pixel, compressed, with masks, and with either row first; a plan that is none gives none. -/
def pictures_come_back : Bool :=
  let (two, few, many) := (picture 13 7 2, picture 21 9 16, picture 40 11 200)
  let masks : Masks := { red := 0xf800, green := 0x07e0, blue := 0x001f }
  let wide : Masks := { red := 0x3ff00000, green := 0x000ffc00, blue := 0x000003ff }
  [Kind.info, .v4, .v5].all (fun kind => [true, false].all fun topDown =>
    returns two { kind, bits := 1, topDown } && returns few { kind, bits := 4, topDown } && returns many { kind, bits := 8, topDown } && returns many { kind, bits := 24, topDown } && returns many { kind, bits := 32, topDown } &&
      returns two { kind, bits := 16, topDown } && returns two { kind, bits := 16, compression := .BI_BITFIELDS, masks, topDown } && returns many { kind, bits := 32, compression := .BI_BITFIELDS, topDown } &&
      returns two { kind, bits := 32, compression := .BI_BITFIELDS, masks := wide, topDown }) &&
    [Kind.info, .v4, .v5].all (fun kind => returns many { kind, bits := 8, compression := .BI_RLE8 } && returns few { kind, bits := 4, compression := .BI_RLE4 } && returns (picture 700 3 3) { kind, bits := 8, compression := .BI_RLE8 } &&
      returns (picture 700 3 3) { kind, bits := 4, compression := .BI_RLE4 }) &&
    returns two { kind := .core, bits := 1 } && returns few { kind := .core, bits := 4 } && returns many { kind := .core, bits := 24 } &&
    (many.file? { bits := 4 }).isNone && (two.file? { kind := .core, bits := 16 }).isNone && (few.file? { bits := 4, compression := .BI_RLE4, topDown := true }).isNone && (two.file? { bits := 24, compression := .BI_BITFIELDS }).isNone &&
    (two.file? { bits := 32, compression := .BI_BITFIELDS, masks := { red := 3, green := 2, blue := 0 } }).isNone
#guard pictures_come_back

/-- spec 066 FR6: with a mask for alpha pixels are transparent, which the two later headers can say, and a number with fewer bits is the nearest share of 255. -/
def masks_say_what_bits_mean : Bool :=
  let p : Picture := { width := 2, height := 1, pixels := #[0x80ff0000, 0x000000ff] }
  let masks : Masks := { red := 0x00ff0000, green := 0x0000ff00, blue := 0x000000ff, alpha := 0xff000000 }
  returns p { kind := .v5, bits := 32, compression := .BI_BITFIELDS, masks } && (p.file? { bits := 32, compression := .BI_BITFIELDS, masks }).isNone &&
    masked 0x7c00 0x5555 = ⟨21, 31⟩ && masked 0 7 = ⟨0, 0⟩ && (Sample.mk 21 31).byte = 173 && (Sample.mk 1 1).byte = 255 && (Sample.mk 0 0).byte = 0 && placed 0x7c00 173 = 0x5400 &&
    (plainMasks 16).color 0x8000 = { red := ⟨0, 31⟩, green := ⟨0, 31⟩, blue := ⟨0, 31⟩ } && (plainMasks 32).color 0xff010203 = { red := ⟨1, 255⟩, green := ⟨2, 255⟩, blue := ⟨3, 255⟩ }
#guard masks_say_what_bits_mean

/-- spec 066 FR6: steps go beyond the picture, over a part of it, and to its end. A pixel that none of them draws is transparent, and nothing is drawn beyond the edges. -/
def steps_are_drawn : Bool :=
  let of (steps : List Step) : List (Option Nat) := (draw 3 2 steps 0 0 (.replicate 6 none)).toList
  of [.pixels [1, 2, 3, 4], .endOfLine, .pixels [5]] = [some 1, some 2, some 3, some 5, none, none] && of [.pixels [1], .move 1 1, .pixels [7], .endOfBitmap, .pixels [9]] = [some 1, none, none, none, none, some 7] &&
    of [.move 0 2, .pixels [1]] = List.replicate 6 none
#guard steps_are_drawn

/-- spec 066 FR6: bytes that are missing leave pixels that are nothing, a short table black ones, and a size that is too large for the limits or for nobody is refused. -/
def files_can_be_cut : Bool :=
  let p := picture 21 9 16
  match p.file? { bits := 24 } with
  | none => false
  | some data =>
    -- The last row in the file is the topmost one.
    let cut := data.extract 0 (data.size - 64 - 30)
    (Bmp.picture cut).toOption.any (fun q => q.pixels.toList.take 21 = List.replicate 21 0 && q.pixels.toList.drop 42 = p.pixels.toList.drop 42 && q.pixels[21 + 10]! = p.pixels[21 + 10]! && q.pixels[21 + 11]! = 0) &&
      (problems cut).toOption = some [.fileSize data.size cut.size, .cut] && (match Bmp.picture data { side := some 20 } with | .error (.limit .side) => true | _ => false) &&
      -- 2^62 pixels, asked for by 54 bytes.
      (match Bmp.picture (Raster.littleEndianBytes (Raster.littleEndianBytes (data.extract 0 18) 4 (2 ^ 31 - 1)) 4 (2 ^ 31 - 1) ++ data.extract 26 54) with | .error (.limit .pixels) => true | _ => false)
#guard files_can_be_cut

/-- spec 066 FR9: a header that says 2^62 pixels takes no more time or memory than the bytes behind it, in what `problems` looks at as well. -/
def many_pixels_cost_nothing : Bool :=
  let of (plan : Plan) : Option (List Problem) := do
    let data ← (picture 21 9 16).file? plan
    let many := Raster.littleEndianBytes (Raster.littleEndianBytes (data.extract 0 18) 4 (2 ^ 31 - 1)) 4 (2 ^ 31 - 1) ++ data.extract 26 data.size
    (problems many).toOption
  of { bits := 24 } = some [.imageSize 576, .cut] && of { bits := 4 } = some [.imageSize 108, .cut] && of { bits := 4, compression := .BI_RLE4 } = some []
#guard many_pixels_cost_nothing

/-- The bytes of a file with other ones from byte `i` on. -/
def with_ (data : ByteArray) (i : Nat) (bytes : List UInt8) : ByteArray := data.extract 0 i ++ ⟨bytes.toArray⟩ ++ data.extract (i + bytes.length) data.size

/-- spec 066 FR6, FR9: what makes a file no bitmap, and what breaks a rule of Microsoft's pages and leaves it one, each by its name. -/
def files_break_rules : Bool :=
  let p := picture 13 7 2
  match p.file? { bits := 8 }, p.file? { kind := .v5, bits := 16, compression := .BI_BITFIELDS, masks := { red := 0xf800, green := 0x07e0, blue := 0x001f } }, p.file? { bits := 8, compression := .BI_RLE8 } with
  | some data, some v5, some runs =>
    let isNone (i : Nat) (bytes : List UInt8) (why : Unreadable) : Bool := match read (with_ data i bytes) with | .error own => own = why | .ok _ => false
    let breaks (data : ByteArray) (i : Nat) (bytes : List UInt8) (rules : List Problem) : Bool := (problems (with_ data i bytes)).toOption = some rules
    isNone 0 [0x42, 0x4e] .noBitmap && isNone 14 [41] (.header 41) && isNone 18 [0] .empty && isNone 22 [0] .empty && isNone 28 [7] (.bitCount 7) && isNone 30 [9] (.compression 9 8) && isNone 30 [2] (.compression 2 8) &&
      (match read (data.extract 0 54) with | .ok b => b.table.isEmpty | _ => false) && (match read (data.extract 0 53) with | .error .short => true | _ => false) && breaks data 6 [1] [.reserved] && breaks data 26 [3] [.planes 3] &&
      breaks data 2 [0] [.fileSize 0 174] && breaks data 34 [1] [.imageSize 1] && breaks runs 34 [1] [.imageSize 1] && breaks data 10 [255, 255] [.start 65535, .cut] &&
      -- One color for two, and more than so many bits can name.
      breaks data 46 [1] [.index 1] && breaks data 46 [1, 1] [.tooManyColors 257, .shortTable 257 2] && breaks v5 (14 + 41) [0xff] [.masks] && breaks v5 (14 + 56) [1] [.colors 0x73524701] && breaks v5 (14 + 108) [3] [.intent 3] &&
      breaks v5 (14 + 120) [1] [.reserved] && breaks runs 22 [0xf9, 0xff, 0xff, 0xff] [.topDown] && breaks runs (runs.size - 1) [0] [.runs]
  | _, _, _ => false
#guard files_break_rules

/-- spec 066 FR6: the two later headers say what the numbers mean: by coordinates, by a profile in the file, or by the name of one. The first header has three bytes for a color of its table, and no number for how many there are. -/
def colors_have_a_meaning : Bool :=
  let p := picture 13 7 2
  let point (x : Int) : CIEXYZ := { ciexyzX := x, ciexyzY := -x, ciexyzZ := 2 ^ 30 }
  let all : List Colors := [.sRgb, .calibrated { ciexyzRed := point 1, ciexyzGreen := point 2, ciexyzBlue := point 3 } 0x23333 0x23334 0x23335, .profile ⟨#[1, 0, 2]⟩, .linked "a.icc".toUTF8]
  let of (kind : Kind) (colors : Colors) : Option Colors := (p.file? { kind, bits := 1, colors }).bind fun data => (read data).toOption.map (·.colors)
  all.all (fun colors => of .v5 colors = some colors) && (all.take 2).all (fun colors => of .v4 colors = some colors) && of .v4 (.profile ⟨#[1]⟩) = some (.unknown ColorSpace.PROFILE_EMBEDDED.number) &&
    of .info (.calibrated default 1 2 3) = some .sRgb && ((p.file? { kind := .core, bits := 4 }).bind fun data => (read data).toOption.map fun b => (b.header.size, b.table.size, b.bits.size, data.size)) = some (12, 16, 56, 14 + 12 + 48 + 56)
#guard colors_have_a_meaning

/-- spec 066 FR6: the name of a linked profile goes up to its 0, whatever the size says, which is one of embedded data. Colors by coordinates are a space with the white of sRGB, and with 16 bits behind the point of each exponent; a table has all
of its colors where none are said to be needed. -/
def colors_are_a_space : Bool :=
  let p := picture 13 7 2
  let sized (size : Nat) : Option Colors := (p.file? { kind := .v5, bits := 1, colors := .linked "a.icc".toUTF8 }).bind fun data => (read (Raster.littleEndianBytes (data.extract 0 134) 4 size ++ data.extract 138 data.size)).toOption.map (·.colors)
  let point (x y z : Int) : CIEXYZ := { ciexyzX := x, ciexyzY := y, ciexyzZ := z }
  let endpoints : CIEXYZTRIPLE := { ciexyzRed := point 1 1 2, ciexyzGreen := point 1 2 1, ciexyzBlue := point 0 0 0 }
  sized 0 = some (.linked "a.icc".toUTF8) && sized 3 = some (.linked "a.icc".toUTF8) &&
    (Colors.calibrated endpoints 0x20000 0x8000 0x10000).space = .measured (some (.powers 2 (mkRat 1 2) 1))
      (some { white := ⟨mkRat 31271 100000, mkRat 32902 100000⟩, red := ⟨mkRat 1 4, mkRat 1 4⟩, green := ⟨mkRat 1 4, mkRat 1 2⟩, blue := ⟨0, 0⟩ }) &&
    Colors.sRgb.space = .srgb && (Colors.profile ⟨#[1]⟩).space = .profile ⟨#[1]⟩ && (Colors.linked ⟨#[1]⟩).space = .unsaid && (Colors.unknown 5).space = .unsaid &&
    (let of (bits used important : Nat) : Nat := (Header.info { (default : BITMAPINFOHEADER) with biBitCount := bits, biClrUsed := used, biClrImportant := important }).colorsImportant
    of 4 0 0 = 16 && of 4 7 0 = 7 && of 4 7 3 = 3 && of 24 0 0 = 0)
#guard colors_are_a_space

/-- spec 066 FR6: what fills up a row is 0, in the bits and in the bytes behind its last pixel, and so is the byte behind an odd number of indices that stand as they are. The size of the pixels may be 0 without a compression only, and an intent is one
of four. -/
def pixels_are_filled_up : Bool :=
  let what (b : Option Bitmap) (change : Bitmap → Bitmap) : Option (List Problem) := b.map fun b => (change b).problems
  let at_ (i : Nat) (byte : UInt8) (b : Bitmap) : Bitmap := { b with bits := Compression.setByte b.bits i byte }
  let made (plan : Plan) : Option Bitmap := ((picture 13 7 2).bitmap? plan).map fun b => { b with header := b.settled }
  let one := made { bits := 1 }
  let own (b : Bitmap) (change : BITMAPV5HEADER → BITMAPV5HEADER) : Bitmap := { b with header := match b.header with | .v5 h => .v5 (change h) | h => h }
  let five := made { kind := .v5, bits := 32, compression := .BI_BITFIELDS }
  let runs (bytes : Array UInt8) (depth : Compression) (bits : Nat) : Option Bitmap :=
    some { header := .info { (default : BITMAPINFOHEADER) with biWidth := 3, biHeight := 1, biPlanes := 1, biBitCount := bits, biCompression := depth.number, biSizeImage := 8 }, table := .replicate (2 ^ bits) ⟨0, 0, 0, 0⟩, bits := ⟨bytes⟩ }
  what one id = some [] && what one (at_ 1 1) = some [.padding] && what one (at_ 7 0x80) = some [.padding] && (one.map fun b => (at_ 1 7 b).picture.toOption.isSome) = some true &&
    what (runs #[0, 3, 1, 2, 3, 0, 0, 1] .BI_RLE8 8) id = some [] && what (runs #[0, 3, 1, 2, 3, 9, 0, 1] .BI_RLE8 8) id = some [.padding] && what (runs #[0, 3, 0x12, 0x30, 0, 1] .BI_RLE4 4) id = some [] &&
    what five id = some [] && what five (own · ({ · with bV5SizeImage := 0 })) = some [.imageSize 0] && what five (own · ({ · with bV5Intent := 0 })) = some [.intent 0]
#guard pixels_are_filled_up

/-- spec 066 FR6: a table begins with the color that most pixels have, and the numbers x, y and z of a color are its shares. -/
def colors_have_an_order : Bool :=
  let p : Picture := { width := 3, height := 2, pixels := #[0xff000001, 0xff000002, 0xff000003, 0xff000002, 0xff000003, 0x00000003] }
  p.table = #[3, 2, 1] && chromaticity? ⟨2, 3, 5⟩ = some (mkRat 1 5, mkRat 3 10, mkRat 1 2) && chromaticity? ⟨2, -2, 0⟩ = none
#guard colors_have_an_order

/-- spec 066 FR6: a PNG file in the place of the pixels is the picture, and breaks a rule when it has another size than the header says. -/
def pictures_stand_inside : Bool :=
  let p := picture 5 3 200
  let scanlines := p.pixels.foldl (init := ByteArray.empty) fun out c => (((out.push (c >>> 16).toUInt8).push (c >>> 8).toUInt8).push c.toUInt8).push (c >>> 24).toUInt8
  let png := ({ header := ⟨5, 3, .truecolorWithAlpha, 8, false⟩, scanlines } : Png.Image).encode { compress := PngFilesTest.store }
  let of (width : Nat) (bits : ByteArray) : Bitmap := { header := .info { (default : BITMAPINFOHEADER) with biWidth := width, biHeight := 3, biCompression := Compression.BI_PNG.number }, bits }
  match (of 5 png).write, (of 6 png).write, (of 5 (png.extract 0 20)).write with
  | some data, some wider, some cut =>
    (Bmp.picture data).toOption = some p && (problems data).toOption = some [] && (Bmp.picture wider).toOption = some p && (problems wider).toOption = some [.inside] &&
      (match Bmp.picture cut with | .error (.inside .BI_PNG) => true | _ => false) && (problems cut).toOption = some [.inside] && (Ico.picture png).toOption = some p &&
      -- The number of bits is the file's own, whatever the header says.
      [1, 8, 32].all fun bits => (Bmp.picture ((data.extract 0 28).push (UInt8.ofNat bits) ++ data.extract 29 data.size)).toOption = some p
  | _, _, _ => false
#guard pictures_stand_inside

/-- spec 066 FR6: a JPEG file in the place of the pixels is the picture in its colors, whether it has gray or luminance and chrominance: red has the luminance 76 and the chrominance 85 and 255, of which the quantization makes 86 and 255. With four components it is no
picture. -/
def jpegs_stand_inside : Bool :=
  let of (samples : List Int) : Option (List UInt32) := do
    let jpeg ← (Jpeg.encode { width := 8, height := 8, components := (samples.map fun v => .of 8 8 fun _ _ => v).toArray } (Jpeg.baseline (samples.map fun _ => (1, 1)))).toOption
    let b : Bitmap := { header := .info { (default : BITMAPINFOHEADER) with biWidth := 8, biHeight := 8, biCompression := Compression.BI_JPEG.number }, bits := jpeg }
    let data ← b.write
    guard ((problems data).toOption = some [])
    (Bmp.picture data).toOption.map (·.pixels.toList)
  of [76] = some (.replicate 64 0xff4c4c4c) && of [76, 85, 255] = some (.replicate 64 0xfffe0002) && of [1, 2, 3, 4] = none
#guard jpegs_stand_inside

/-! ## Icons and cursors -/

/-- spec 066 FR6: a file of icons has its pictures in their order, with their transparent pixels: from alpha values, or from the mask behind a bitmap with a table. An entry of 256 pixels says 0. -/
def icons_come_back : Bool :=
  let hole (p : Picture) : Picture := { p with pixels := p.pixels.mapIdx fun i pixel => if i % 5 = 2 then 0 else pixel }
  let (small, large) := (hole (picture 13 7 2), hole (picture 256 2 2))
  let comes (kind : Ico.Kind) (bits : Nat) (hotSpot : Option (Nat × Nat)) : Bool := match (Ico.write kind [(small, 3, 4), (large, 5, 6)] bits).bind fun data => (Ico.read data).toOption with
    | none => false
    | some f =>
      f.kind = kind && f.entries.toList.map (fun e => (Ico.sideOf e.size.width, Ico.sideOf e.size.height)) = [(13, 7), (256, 2)] && f.hotSpot? 1 = hotSpot &&
        f.entries.toList.map (fun e => (Ico.picture (f.bytes e)).toOption) = [some small, some large]
  comes .icon 32 none && comes .cursor 32 (some (5, 6)) && comes .icon 8 none && comes .icon 1 none && (Ico.write .icon [(picture 257 1 2, 0, 0)]).isNone && (Ico.write .icon []).isNone
#guard icons_come_back

/-- spec 066 FR6: with a mask for alpha values these count, and with values that are all 0 the mask of the entry does, as far as it is there. -/
def masks_are_beside_alpha_values : Bool :=
  let pixels : Array UInt32 := #[0x80ff0000, 0xff00ff00]
  let masks : Masks := { red := 0x00ff0000, green := 0x0000ff00, blue := 0x000000ff, alpha := 0xff000000 }
  -- One row with its height twice, and a mask with the first of two bits.
  let twice (h : Header) : Header := match h with | .v5 own => .v5 { own with bV5Height := 2 } | .info own => .info { own with biHeight := 2 } | h => h
  let of (plan : Plan) (mask : List UInt8) : Option (Array UInt32) := do
    let b ← ({ width := 2, height := 1, pixels } : Picture).bitmap? plan
    (Ico.picture ({ b with header := twice b.header, bits := b.bits ++ ⟨mask.toArray⟩ } : Bitmap).dib).toOption.map (·.pixels)
  of { kind := .v5, bits := 32, compression := .BI_BITFIELDS, masks } [0xff, 0, 0, 0] = some pixels && of { bits := 32 } [0x80, 0, 0, 0] = some #[0, 0xff00ff00] && of { bits := 32 } [] = some #[0xffff0000, 0xff00ff00]
#guard masks_are_beside_alpha_values

/-- spec 066 FR6: the mask of an entry stands behind the runs of its bitmap, also where these have fewer bytes than whole rows or more, and a pixel that no run has is transparent whatever the mask says. Here are four pixels in red with 8 bits, and a mask
with the second of them. -/
def masks_are_behind_runs : Bool :=
  let header : Header := .info { (default : BITMAPINFOHEADER) with biWidth := 4, biHeight := 2, biBitCount := 8, biCompression := Compression.BI_RLE8.number }
  let of (runs : Array UInt8) : Option (Array UInt32) := (Ico.picture ({ header, table := .replicate 256 { rgbBlue := 0, rgbGreen := 0, rgbRed := 255, rgbReserved := 0 }, bits := ⟨runs ++ #[0x40, 0, 0, 0]⟩ } : Bitmap).dib).toOption.map (·.pixels)
  let red : UInt32 := 0xffff0000
  of #[4, 1, 0, 1] = some #[red, 0, red, red] && of #[1, 1, 1, 1, 1, 1, 1, 1, 0, 1] = some #[red, 0, red, red] && of #[2, 1, 0, 2, 1, 0, 1, 1, 0, 1] = some #[red, 0, 0, red]
#guard masks_are_behind_runs

/-- spec 066 FR6: a file of icons that is written breaks no rule, and one that does says which: a number of colors that no entry can say, a reserved byte, bytes beyond the end, another size than that of the picture, and an entry with the oldest of the
headers, which has no picture. -/
def icons_break_rules : Bool :=
  let p := picture 13 7 2
  match Ico.write .icon [(p, 0, 0)] 1, (p.bitmap? { kind := .core, bits := 1 }).map (·.dib) with
  | some data, some core =>
    let of (i : Nat) (byte : UInt8) : Option (List Ico.Problem) := (Ico.read (Compression.setByte data i byte)).toOption.map (·.problems)
    of 0 0 = some [] && of 8 5 = some [.colorCount 0 5] && of 9 1 = some [.reserved 0] && of 6 14 = some [.size 0] && of 7 0 = some [.size 0] && (of 21 1).map (·.head?) = some (some (.place 0)) && (of 18 6).map (·.head?) = some (some (.place 0)) &&
      -- 40 bytes for the header, 8 for the table, and 28 for each of the rows and the mask.
      of 14 103 = some [.cut 0] && of 14 104 = some [] &&
      (match Ico.picture core with | .error (.bitmap (.file (.header 12))) => true | _ => false)
  | _, _ => false
#guard icons_break_rules

/-! ## What browsers show -/

open Images.Browser (Profile)

/-- What each of the three shows: Chromium, Firefox and WebKit. -/
def seen (data : ByteArray) : List (Option (List UInt32)) := [Profile.chromium, .firefox, .webkit].map fun p => (Browser.bitmap? p data).map (·.pixels.toList)

/-- Numbers with 32 bits as bytes, the lowest one first. -/
def words (all : List Nat) : ByteArray := all.foldl (Raster.littleEndianBytes · 4 ·) .empty

/-- A file with a header of so many bytes for a picture of 2 pixels by 1, and what stands behind the header. -/
def small (size bits compression : Nat) (rest pixels : ByteArray) (height : Nat := 1) : ByteArray :=
  let header := words [size, 2, height, 1 + bits * 65536, compression, 0, 0, 0, 0, 0] ++ rest
  "BM".toUTF8 ++ words [14 + header.size + pixels.size, 0, 14 + header.size] ++ header ++ pixels

/-- spec 066 FR6, FR15: headers of 52 and 56 bytes have masks, which WebKit does not know. Four masks behind the first header, 2 bits for a pixel and the number of `BI_JPEG` for runs of whole colors are Chromium's, the last one with a header of OS/2, which has 64 bytes. -/
def browsers_read_more_headers : Bool :=
  let pixels := words [0x80010203, 0x00040506]
  let masks := words [0xff0000, 0xff00, 0xff]
  let (opaque_, clear) : List UInt32 × List UInt32 := ([0xff010203, 0xff040506], [0x80010203, 0x00040506])
  seen (small 52 32 3 masks pixels) = [some opaque_, some opaque_, none] && seen (small 56 32 3 (masks ++ words [0xff000000]) pixels) = [some clear, some clear, none] &&
    seen (small 40 32 6 (masks ++ words [0xff000000]) pixels) = [some clear, none, none] && seen (small 40 2 0 (words [1, 2, 3, 4]) (words [0x60])) = [some [0xff000002, 0xff000003], none, none] &&
    -- Two pixels in red, and the end.
    seen (small 64 24 4 (words [0, 0, 0, 0, 0, 0]) ⟨#[2, 0, 0, 255, 0, 1]⟩) = [some [0xffff0000, 0xffff0000], none, some [0xffff0000, 0xffff0000]] &&
    -- 41 bytes are no size for a header but in Firefox.
    seen (small 41 24 0 ⟨#[0]⟩ pixels) = [none, some [0xff010203, 0xff050680], none]
#guard browsers_read_more_headers

/-- spec 066 FR6, FR15: 9 of 31 is 74.03 of 255; its bits again and again are 01001010, and with zeros behind them 01001000. Alpha values that are all 0 are none in WebKit, and with the first other one all pixels before it are gone. -/
def browsers_round_in_three_ways : Bool :=
  -- Chromium shows nothing of a file that ends within 12 bytes behind such a header.
  let v5 (alpha : Nat) (pixels : ByteArray) : ByteArray := small 124 32 3 (words [0xff0000, 0xff00, 0xff, alpha, 0x73524742] ++ ⟨.replicate 64 0⟩) (pixels ++ words [0])
  seen (small 40 16 0 .empty (words [9 ||| 31 * 1024])) = [some [0xffff004a, 0xff000000], some [0xffff004a, 0xff000000], some [0xfff80048, 0xff000000]] &&
    seen (small 40 16 0 .empty (words [3])) = [some [0xff000019, 0xff000000], some [0xff000018, 0xff000000], some [0xff000018, 0xff000000]] &&
    seen (v5 0xff000000 (words [0x00010203, 0x00040506])) = [some [0x00010203, 0x00040506], some [0x00010203, 0x00040506], some [0xff010203, 0xff040506]] &&
    seen (v5 0xff000000 (words [0x00010203, 0x80040506])) = [some [0x00010203, 0x80040506], some [0x00010203, 0x80040506], some [0, 0x80040506]]
#guard browsers_round_in_three_ways

/-- spec 066 FR6, FR9, FR15: a row that is missing is clear, clear and black; an index without a color is black but in WebKit, where the picture ends; pixels that no run has are black in Chromium, and clear in the others; and three pixels that stand as they are where there is
room for two are cut in Chromium, and end the picture in the others. -/
def browsers_end_pictures_in_three_ways : Bool :=
  let table := words (0x00ff0000 :: 0x0000ff00 :: List.replicate 254 0)
  let runs (bytes : Array UInt8) (height : Nat) : ByteArray := small 40 8 1 table ⟨bytes⟩ height
  let (red, green, black) : UInt32 × UInt32 × UInt32 := (0xffff0000, 0xff00ff00, 0xff000000)
  seen (small 40 24 0 .empty ⟨#[0, 0, 255, 0, 255, 0, 0, 0]⟩ 2) = [some [0, 0, red, green], some [black, black, red, green], some [0, 0, red, green]] &&
    seen ((small 40 8 0 (words [0x00ff0000]) ⟨#[0, 1, 0, 0]⟩).extract 0 46 ++ words [1, 0] ++ words [0x00ff0000] ++ ⟨#[0, 1, 0, 0]⟩) = [some [red, black], some [red, black], some [red, 0]] &&
    seen (runs #[1, 0, 0, 1] 1) = [some [red, black], some [red, black], some [red, 0]] && seen (runs #[1, 0, 0, 0, 0, 1] 1) = [some [red, black], some [red, 0], some [red, 0]] &&
    seen (runs #[0, 3, 0, 1, 1, 0, 0, 1] 1) = [some [red, green], some [black, black], some [0, 0]]
#guard browsers_end_pictures_in_three_ways

/-- spec 066 FR6, FR15: the largest entry is an icon's picture; of two as large Chromium and WebKit take the one with more bits, and Firefox the last one that has no fewer. An entry whose picture has another size than it says has a clear one of the size that it says, but where two have
the same size Firefox looks for itself. -/
def browsers_choose_an_entry : Bool :=
  let plain (width height : Nat) (color : UInt32) : Picture := { width, height, pixels := .replicate (width * height) color }
  let of (pictures : List Picture) (change : ByteArray → ByteArray := id) : List (Option (Nat × Nat × UInt32)) := match Ico.write .icon (pictures.map fun p => (p, 1, 32)) 32 with
    | none => []
    | some data => [Profile.chromium, .firefox, .webkit].map fun p => (Browser.icon? p (change data)).map fun q => (q.width, q.height, q.pixels[0]!)
  let (red, green) : UInt32 × UInt32 := (0xffff0000, 0xff00ff00)
  let all (p : Nat × Nat × UInt32) := List.replicate 3 (some p)
  of [plain 4 4 red, plain 8 8 green] = all (8, 8, green) && of [plain 8 8 red, plain 4 4 green] = all (8, 8, red) &&
    of [plain 8 8 red, plain 8 8 green] = [some (8, 8, red), some (8, 8, green), some (8, 8, red)] &&
    -- The width that an entry says is at its first byte.
    of [plain 4 4 red] (with_ · 6 [9]) = all (9, 4, 0) && of [plain 4 4 red, plain 4 4 green] (with_ · 6 [9]) = [some (9, 4, 0), some (9, 4, 0), some (9, 4, 0)] &&
    of [plain 4 4 red, plain 2 2 green] (with_ · 22 [4, 4]) = [some (4, 4, red), some (4, 4, red), some (4, 4, red)] && of [plain 4 4 red] (·.extract 0 21) = [none, none, none]
#guard browsers_choose_an_entry

end Images.BmpTest
