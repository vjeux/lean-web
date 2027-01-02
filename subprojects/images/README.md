# Image formats

Images, decoded exactly: PNG, APNG, GIF, JPEG, WebP, AVIF, JPEG XL, BMP and ICO, with the metadata that browsers read.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `lake build Images`.

**The pixels of a PNG file.** `read` takes any bytes: what there is of a file, how the reading ended, and everything that is wrong with it.

```lean
import Compression.Bytes
import Images.Png.Decode

open Images.Png

/-- A red pixel, and a blue one that is half transparent. -/
def file := Compression.hex "8950 4e47 0d0a 1a0a 0000 000d 4948 4452 0000 0002 0000 0001 0806 0000 00f4 227f 8a
  0000 0014 4944 4154 7801 0109 00f6 ff00 ff00 00ff 0000 ff80 0f7a 037e 4a6e 700c 0000 0000 4945 4e44 ae42 6082"

/-- The width of a picture, how many of its pixels in the first row are there, and these. -/
def firstRow (file : ByteArray) : Option (Nat × List Pixel) :=
  (read file).1.static?.map fun decoded =>
    let image := decoded.image
    let there := (List.range image.header.width).filter fun x => image.header.isThere image.scanlines x 0
    (image.header.width, there.map fun x => image.pixel x 0)

#eval firstRow file
-- some (2, [{ red := 255, green := 0, blue := 0, alpha := 255 }, { red := 0, green := 0, blue := 255, alpha := 128 }])
#eval ((read file).1.problems, (read file).2)
-- (#[], Images.Png.Stopped.atEnd)

-- of a file that is cut short, what is there
#eval (firstRow (file.extract 0 48), (read (file.extract 0 48)).2)
-- (some (2, []), Images.Png.Stopped.needsInput)

-- no image that is wider or higher than you like
#eval ((read file).1.static? { side := some 1 }).isSome
-- false
```

A few bytes can ask for billions of pixels, so give a limit for files that you don't know. `animation?` gives the frames of an animated file and `play` what each of them shows, `colorSpace?` which chunk says what the colors are, and `texts` its texts.

**Write one.** An encoder is free to choose the filters, the size of the chunks and how to compress. Nothing here compresses yet, so this one only stores:

```lean
import Compression.Adler32
import Images.Png.Encode
import Images.Png.Text

open Raster Images.Png

/-- A zlib stream that only stores, for up to 65535 bytes. -/
def store (data : ByteArray) : ByteArray :=
  ⟨#[0x78, 0x01, 1]⟩ ++ littleEndianBytes .empty 2 data.size ++ littleEndianBytes .empty 2 (65535 - data.size) ++ data ++
    bigEndianBytes 4 (Compression.Adler32.of data).toNat

/-- 4 by 2 pixels, from black on the left to red on the right. -/
def picture : Image :=
  let header : Header := { width := 4, height := 2, type := .truecolor, bitDepth := 8, interlaced := false }
  { header, scanlines := header.scanlines fun x _ sample => if sample = 0 then x * 85 else 0 }

def file := picture.encode { compress := store } [.tEXt { keyword := "Title".toUTF8, textString := "Red".toUTF8 }]

#eval file.size
-- 115
#eval (read file).1.static?.map fun decoded => decoded.image.pixel 2 1
-- some { red := 170, green := 0, blue := 0, alpha := 255 }
#eval (read file).1.texts
-- [{ keyword := "Title", language := "", translated := "", text := "Red" }]
```

**A JPEG file,** written and read again. `decode` knows every process of the standard: baseline, 12 bits, progressive, lossless and hierarchical, with Huffman and arithmetic coding.

```lean
import Images.Jpeg.Decode
import Images.Jpeg.Encode

open Images.Jpeg

/-- 4 by 2 samples, from black on the left to white on the right. -/
def gray : Picture := { width := 4, height := 2, components := #[.of 4 2 fun x _ => x * 85] }

def file : ByteArray := (encode gray baseline).toOption.getD .empty

#eval file.size
-- 592
#eval (decode file).toOption.map fun d => (d.width, d.height, d.components.map (·.2.values), d.problems)
-- some (4, 2, #[#[0, 94, 162, 255, 0, 94, 162, 255]], #[])

-- of a file that is cut short, what is there, and what is wrong
#eval (decode (file.extract 0 583)).toOption.map fun d => (d.isWhole, d.problems.size)
-- some (false, 1)

-- no image that is wider or higher than you like
#eval (decode file { side := some 3 }).toOption.isSome
-- false
```

Each component comes in its own size, for a file can have fewer samples of its colors than of its luminance. `Files.said` says what a file tells about its colors in the segments of JFIF, the ICC and Adobe, and `Files.toRgb` converts them. `Decoded.picture?` makes one picture of all: each pixel has the nearest sample of a smaller component, for no text says how there are more of them.

**A damaged JPEG file as a browser shows it.** The standard leaves open what happens then, and browsers have libjpeg-turbo. `Images.Jpeg.Libjpeg` is that decoder, written from the source of its version 3.2.2, which is its authors' and has the license of the Independent JPEG Group and BSD-3-Clause ([its LICENSE.md](https://github.com/libjpeg-turbo/libjpeg-turbo/blob/main/LICENSE.md)): `show_` gives its pixels, also those of a file that is cut or has a wrong byte.

```lean
import Images.Jpeg.Encode
import Images.Jpeg.Libjpeg.Shown

open Images.Jpeg

/-- 16 by 2 samples in four shades. -/
def shades : ByteArray := (encode { width := 16, height := 2, components := #[.of 16 2 fun x _ => x / 4 * 85] } baseline).toOption.getD .empty

/-- The lines of what libjpeg-turbo 3.2.2 shows. -/
def lines (file : ByteArray) : Option (Array (List UInt8)) := (Libjpeg.show_ file).toOption.map fun s => s.lines.map (·.toList)

#eval (lines shades).map (·.map (·.take 8))
-- some #[[0, 1, 0, 0, 86, 85, 83, 85], [0, 1, 0, 0, 86, 85, 83, 85]]

-- without its last bytes: the first block is whole, and the second one is not
#eval (lines (shades.extract 0 (shades.size - 5))).map (·.map (·.take 8))
-- some #[[0, 1, 0, 0, 86, 85, 83, 85], [0, 1, 0, 0, 86, 85, 83, 85]]
#eval (lines (shades.extract 0 (shades.size - 5))).map (·.map (·.drop 8))
-- some #[[0, 255, 47, 218, 237, 255, 228, 255], [255, 41, 190, 153, 255, 255, 252, 255]]
```

Around it each browser has its own way: lines that never came are clear in Chromium and WebKit, and white in Firefox, and each reads the parts of a color profile and the entries of Exif in another way. `Images.Jpeg.Browser` has all three.

```lean
import Images.Jpeg.Encode
import Images.Jpeg.Browser

open Images.Jpeg

/-- One column of 24 shades, without the last bytes of its file. -/
def column : ByteArray :=
  let file := (encode { width := 1, height := 24, components := #[.of 1 24 fun _ y => y * 10] } baseline).toOption.getD .empty
  file.extract 0 (file.size - 7)

/-- The last three pixels, each with its alpha, red, green and blue. -/
def last (profile : Images.Browser.Profile) : Option (List UInt32) := (Browser.film? profile column).map fun film => film.still.pixels.toList.drop 21

#eval last .chromium
-- some [0, 0, 0]
#eval last .firefox
-- some [4294967295, 4294967295, 4294967295]
```

**Which way up a picture is,** and how large an element is that shows it, by what a camera has written beside it. `Images.Exif.Structure` reads that as its standard says, in a JPEG file, in the chunk `eXIf` of a PNG file or by itself, and `Images.Exif.Browser` as each of the three browsers does.

```lean
import Compression.Bytes
import Images.Exif.Browser.Firefox
import Images.Jpeg.Exif

open Images.Exif

/-- Two entries about the way up, 6 and 3, and nothing else. -/
def twice := Compression.hex "4d4d 002a 0000 0008 0002 0112 0003 0000 0001 0006 0000 0112 0003 0000 0001 0003 0000 0000 0000"

-- a quarter of a turn, clockwise: of two entries the first one counts here
#eval (attributes? twice).map fun own => (own.said 24 16).way.quarters
-- some 1

-- and the last one in Firefox
#eval (Browser.firefox? twice 0 24 16).map fun own => own.way.quarters
-- some 2

-- in a JPEG file it stands behind a name, in a segment for applications
#eval (Images.Jpeg.Exif.said [(1, Images.Jpeg.Exif.name ++ twice)] 24 16).way.size 24 16
-- (16, 24)
```

**A GIF file,** with an image in two colors, written and read again. `play` draws its images one after the other, and gives the screen after each of them with how long it stays.

```lean
import Images.Gif.Check

open Images.Gif

/-- 4 by 2 pixels, black and white in turn. -/
def checkered : Image :=
  encoded { imageLeftPosition := 0, imageTopPosition := 0, imageWidth := 4, imageHeight := 2, localColorTableFlag := false, interlaceFlag := false,
            sortFlag := false, reserved := 0, sizeOfLocalColorTable := 0 }
    none (codeSizeFor 2) ⟨#[0, 1, 0, 1, 1, 0, 1, 0]⟩

def gif : Option ByteArray := Stream.write {
  screen := { logicalScreenWidth := 4, logicalScreenHeight := 2, globalColorTableFlag := true, colorResolution := 0, sortFlag := false,
              sizeOfGlobalColorTable := 0, backgroundColorIndex := 0, pixelAspectRatio := 0 }
  colors := some #[⟨0, 0, 0⟩, ⟨255, 255, 255⟩]
  blocks := #[.image checkered] }

#eval gif.map (·.size)
-- some 36
/-- How much red the screen has at each pixel, for each frame, and how long the frame stays. -/
def reds (file : ByteArray) : Option (Array (Array Nat × Nat)) :=
  (read file).toOption.bind fun r => (r.stream.play {} { side := some 1000 }).toOption.map fun (p, _) =>
    p.frames.map fun frame => (frame.shown.pixels.map fun color => (color.map (·.red)).getD 0, frame.delay)

#eval gif.bind reds
-- some #[(#[0, 255, 0, 255, 255, 0, 255, 0], 0)]
#eval gif.bind fun file => (read (file.extract 0 30)).toOption.map (·.problems)
-- some [Images.Gif.Problem.stopped (Images.Gif.Stop.end), Images.Gif.Problem.codes none, Images.Gif.Problem.clear]
```

**A WebP file,** written without loss and read again. `File.picture` gives a still image, lossless or lossy, and `File.play` each canvas of an animation. A pixel is a number with 8 bits each for alpha, red, green and blue.

```lean
import Images.Webp.Check
import Images.Webp.Encode

open Images.Webp

/-- 3 by 2 pixels: a transparent one, and shades of green. -/
def leaf : Picture := { width := 3, height := 2, pixels := #[0, 0xff00ff00, 0xff00c000, 0xff008000, 0xff004000, 0xff000000] }

def webp : Option ByteArray := leaf.file { transforms := [.predictor 2], cacheBits := 2 }

#eval webp.map (·.size)
-- some 50
#eval (webp.bind fun file => ((read file).toOption.bind (·.picture.toOption)).map (·.pixels)) == some leaf.pixels
-- true
#eval webp.bind fun file => ((read (file.extract 0 45)).toOption.map (·.problems))
-- some [Images.Webp.Problem.cut, Images.Webp.Problem.picture (Images.Webp.Stop.lossless (Images.Webp.Wrong.end))]
```

**A bitmap file,** compressed by its runs, and an icon file with the same picture:

```lean
import Images.Bmp.Browser.Page
import Images.Bmp.Check

open Images.Bmp

/-- 6 by 2 pixels: a red row over a blue one. -/
def flag : Picture := { width := 6, height := 2, pixels := .replicate 6 0xffff0000 ++ .replicate 6 0xff0000ff }

def bmp : Option ByteArray := flag.file? { bits := 8, compression := .BI_RLE8 }

#eval (bmp.bind fun file => (picture file).toOption) == some flag
-- true
#eval bmp.bind fun file => (read file).toOption.map fun b => (steps .eight b.bits 9 0 #[]).1
-- some #[Images.Bmp.Step.pixels [1, 1, 1, 1, 1, 1], Images.Bmp.Step.endOfLine, Images.Bmp.Step.pixels [0, 0, 0, 0, 0, 0],
--   Images.Bmp.Step.endOfBitmap]
#eval bmp.bind fun file => (problems (file.extract 0 66)).toOption
-- some [Images.Bmp.Problem.fileSize 70 66, Images.Bmp.Problem.runs]

-- what a page in WebKit has of the file without its last 4 bytes: the row that is there, and nothing above it
#eval (bmp.bind fun file => Browser.Webkit.bitmap? (file.extract 0 66)) ==
  some { flag with pixels := .replicate 6 0 ++ .replicate 6 0xff0000ff }
-- true
#eval ((Images.Ico.write .cursor [(flag, 2, 1)]).bind fun file => (Images.Ico.read file).toOption).bind (·.hotSpot? 0)
-- some (2, 1)
```

**An AVIF file,** in the short form that the newest edition of its container has. `Heif.open_` takes any AVIF file, `choose` says what is to be seen of it, and `picture` gives its planes with what their numbers mean. This library is made of standards that are sold, so it is one of its own: `lake build Heif`.

```lean
import Compression.Bytes
import Heif.Sequence

open Heif

/-- 8 by 8 pixels, from dark in the corner to light. -/
def slope := Compression.hex "0000 0010 6674 7970 6d69 6633 6176 6966 0000 002f 6d69 6e69 0808 070f 8800 6c81 000c 0012 000a 0518 08bf ec02 3211 1c80
  0400 0005 9ff0 04a6 1d01 61d4 8906 80"

/-- What an image element shows of a file: the number of an item and its picture. -/
def still (file : ByteArray) (limits : Images.Limits := {}) : Except Stop (Nat × Raster.Picture) := do
  match ← (← open_ file (limits := limits)).choose .still with
  | .item id own => return (id, own.picture)
  | .sequence id _ => throw (.noImage id)

#eval (still slope).toOption.map fun (id, p) => (id, p.width, p.height, p.space, p.matrix)
-- some (1, 8, 8, Raster.Space.codePoints 1 13, 6)

-- the first line of its luma
#eval (still slope).toOption.bind fun (_, p) => p.planes[0]?.map fun luma => (List.range p.width).map fun x => (luma.plane.sample? x 0 .luma).getD 0
-- some [79, 82, 95, 109, 124, 140, 155, 163]

-- a file that is cut short says why it shows nothing, and so does one that is larger than you like
#eval [still (slope.extract 0 60), still slope { side := some 7 }].map fun
  | .error why => some why
  | .ok _ => none
-- [some (Heif.Stop.brand), some (Heif.Stop.limit (Images.Limit.side))]
```

`choose .moving` gives the sequence of a file that has one, with its timeline, how often it is played, and the picture of any sample. `Heif.Source` has the items of a file, and `Heif.propertiesOf` what the file says of each. An item that needs something this library doesn't know is refused, and a group of alternatives goes on to its next one.

**A PNG file as a browser shows it.** The three pinned browsers show some files otherwise than the standard says, damaged ones above all, and each has its own arithmetic for colors. Each has a module for each format, by its sources: `Images.Png.Browser.Chromium`, `Images.Png.Browser.Firefox`, `Images.Png.Browser.Webkit`, and the same for GIF and for bitmaps; `Page` beside them asks the one that you name. This pixel says by numbers of ITU-T H.273 that its primaries are those of BT.2020, and WebKit doesn't look at them.

```lean
import Compression.Bytes
import Images.Png.Browser.Page

open Images.Browser Images.Png.Browser

def file := Compression.hex "8950 4e47 0d0a 1a0a 0000 000d 4948 4452 0000 0001 0000 0001 0802 0000 0090 7753 de00 0000 0463 4943 5009 0d00 0159 dd13 dd
  00 0000 0f49 4441 5478 0101 0400 fbff 00c8 6432 0356 015f 3a7a aca4 0000 0000 4945 4e44 ae42 6082"

/-- Alpha, red, green and blue of the first pixel. -/
def first (browser : Profile) : Option (List Nat) := (still? browser file).map fun p => [24, 16, 8, 0].map fun k => ((p.pixels[0]! >>> k) &&& 255).toNat

#eval [Profile.chromium, .firefox, .webkit].map first
-- [some [255, 241, 76, 29], some [255, 241, 76, 29], some [255, 200, 100, 50]]
```

`film?` plays an animation with the times of a browser. An ICC profile in the file goes through the color module of each: skcms, qcms and Little CMS ([`Raster`](../raster/README.md)).

**What is in a PNG file,** chunk by chunk, each with the fields that the standard gives it:

```lean
import Compression.Bytes
import Images.Png.Chunks

open Raster Images.Gen.Png

/-- A picture of one black pixel. -/
def file := Compression.hex "8950 4e47 0d0a 1a0a 0000 000d 4948 4452 0000 0001 0000 0001 0800 0000 003a 7e9b 55
  0000 000a 4944 4154 789c 6360 0000 0002 0001 48af a471 0000 0000 4945 4e44 ae42 6082"

#eval (Images.Png.chunks file).map fun chunks => chunks.map (·.2)
-- some [some (Images.Gen.Png.ChunkData.IHDR
--    { width := 1,
--      height := 1,
--      bitDepth := 8,
--      colorType := 0,
--      compressionMethod := 0,
--      filterMethod := 0,
--      interlaceMethod := 0 }),
--  some (Images.Gen.Png.ChunkData.IDAT { imageData := [120, 156, 99, 96, 0, 0, 0, 2, 0, 1] }),
--  some (Images.Gen.Png.ChunkData.IEND {  })]

/-- The width and the height of a picture. -/
def size (file : ByteArray) : Option (Nat × Nat) :=
  match Images.Png.chunks file with
  | some ((_, some (.IHDR header)) :: _) => some (header.width, header.height)
  | _ => none

#eval size file
-- some (1, 1)

-- a file that is cut short is none
#eval size (file.extract 0 20)
-- none
```

A chunk whose type the standard doesn't define has `none` in the place of its data, and so has one whose data have too many bytes or too few.

**Every structure can be written, too.** `layout` says how the fields stand in bytes, in both directions:

```lean
import Images.Gen.Png.ChunkData

open Raster Images.Gen.Png

def modified : tIME := { year := 2026, month := 12, day := 30, hour := 1, minute := 2, second := 3 }

#eval tIME.layout.write modified
-- [7, 234, 12, 30, 1, 2, 3]
#eval tIME.layout.of ⟨#[7, 234, 12, 30, 1, 2, 3]⟩ == some modified
-- true

-- a layout is about the form; what the standard asks of the values is apart
#eval ({ modified with month := 13 } : tIME).isInRange
-- false
```

**Which chunks may stand where,** by the rules of the standard's table:

```lean
import Images.Gen.Png.Order

open Images.Gen.Png

/-- The chunks that stand in the wrong place, are missing, or are there too often. `none` is for one that the standard doesn't define. -/
def wrong := Images.Png.broken (criticalChunks ++ ancillaryChunks)

#eval wrong [some .IHDR, some .gAMA, some .PLTE, some .IDAT, some .IDAT, none, some .IEND]
-- []
#eval wrong [some .IHDR, some .PLTE, some .gAMA, some .IDAT, some .tEXt, some .IDAT]
-- [Images.Gen.Png.ChunkType.IDAT, Images.Gen.Png.ChunkType.IEND, Images.Gen.Png.ChunkType.gAMA]
```

**In a proof of your own:** what an encoder writes is what a decoder reads, a filter is undone by its inverse, and a file has only one reading.

```lean
import Images.Png.EncodeLaws

open Images.Png Images.Gen.Png

example (image : Image) (valid : image.IsValid) (encoder : Encoder) (zlib : MakesZlib encoder.compress) : (read (image.encode encoder)).2 = .atEnd :=
  (png_round_trip (depths := none) valid zlib nofun).1

example (x left up corner : UInt8) : FilterType.paeth.recon (FilterType.paeth.filt x left up corner) left up corner = x :=
  FilterType.recon_filt ..

example (file : ByteArray) (chunks : Array Chunk) (h : datastream.of file = some chunks) : datastream.write chunks = file :=
  ((Images.Png.datastream_iff file chunks).1 h).2
```

`Images.Png.png_grows` says that more bytes never show fewer pixels: each one that is there stays as it is. `Images.Png.reference_round_trip` goes further than the round trip above: whatever a picture has, and in whichever of PNG's color types and depths it is written, the picture that comes back is the same.

**A JPEG XL file:** `JpegXl.File.read` takes it apart, and `JpegXl.File.seen` gives every frame that is shown, the right way up, with its colors and transparency as real samples and with how long it stays. `JpegXl.decode` has the frames of a codestream with all their channels, and `JpegXl.Jpeg.of` makes the JPEG file again that one was packed from, byte by byte. `JpegXl.File.alternate` gives the image that a gain map in the file makes for another display. All files of the standard's own suite come within its bounds.

**Not there yet:** gain maps of JPEG files, and what browsers do otherwise than the standards, but for PNG, for GIF, for bitmaps and icons, for JPEG and for the colors of lossy WebP files. `read` gives the pixels of a PNG as the file has them, and converts no color. Of the suites of files those of PNG, of GIF, of JPEG and of bitmaps and icons run in this repository yet, and nothing here is fast.

- [Spec 066](specs/066-images/spec.md) says what it has to do, and which tests hold it to that; its [plan](specs/066-images/plan.md) says what comes next.
- `lean/Images/` is its library, `Images`. It may import `Compression`, `Raster` and `Codecs`, and Lean's own library. What is in `Gen/` is generated from the text of the standard. `lean/Heif/` is a library of its own, `Heif`, with AVIF and what of HEIF browsers read, which also imports `Mp4`, and `lean/JpegXl/` another one, `JpegXl`.
- `crates/images-texts/` reads the texts, and `crates/heif-texts/` and `crates/jxl-texts/` those that are sold, whose sentences stand nowhere in this repository. `spec-data/` has the license of each text that is quoted. `tests/` is for its own cases and what its suites are expected to do.

**Licenses.** What the texts leave open and programs decide is ported from these programs, and keeps their licenses: `spec-data/<program>/<version>/LICENSE.md` has each of them with what is from where, for Skia, Chromium, Wuffs, the crates `png` and `image`, Firefox, WebKit, libpng, libjpeg-turbo, libwebp, libjxl, jxl-rs and CrabbyAvif. Some are not as free as the MIT license of the rest: the readers for Firefox are under the Mozilla Public License 2.0. This software is based in part on the work of the Independent JPEG Group.

GIF is a service mark of CompuServe, who own the format: [their notice](spec-data/gif89a/1990-07/LICENSE.md).

To build it and to check it alone, from the root of the repository:

```
lake build Images
cargo xtask full-check --cycle --sub-project images
```
