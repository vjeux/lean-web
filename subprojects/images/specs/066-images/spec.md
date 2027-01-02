**ID**: `066-images` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: images · **Builds on**: spec 060, spec 062, spec 065, spec 068

# Image formats

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Image loading, decoded exactly: PNG and APNG, GIF, JPEG, WebP, AVIF, JPEG XL, BMP, ICO and CUR, with the metadata browsers read (orientation, resolution, color profiles, gain maps), what shows while the bytes arrive, how animations run, and the files a canvas writes. Each format's specification defines its decoding; where it leaves room (JPEG's inverse DCT and chroma upsampling, what a damaged file gives), each engine profile pins its engine's decoder, so a browser's decoded pixels can be checked exactly. A standalone sub-project (spec 060).

This spec goes from bytes to pixels and back. Fetching, `srcset`, lazy loading, events and `decode()` are spec 023's; drawing, resampling, color conversion and ICC transforms are spec 065's; DEFLATE, Brotli and LZW are spec 062's; AV1's decoding process, and VP8's between frames, are spec 068's; SVG documents used as images are spec 023's.

## Terms

- **Decoded image**: the pixels of each frame, their color space, bit depth and alpha, the timing of the frames, and the orientation and density of an image, before it is drawn (spec 065 FR6).
- **Conformance images**: the suites of FR10, each pinned (spec 003 FR7).
- **Damaged**: not what the format's specification allows: truncated, corrupted, or written wrong.
- **Partial image**: what an image shows when only a part of its bytes has arrived.
- **Default image**: what a format defines to be shown when an animation does not run.

## Standards

Each is pinned at its latest published version (spec 003 FR7).

| Standard | What of it | Here |
|---|---|---|
| Portable Network Graphics (PNG), third edition | datastream structure and chunk ordering (§5), color types and alpha (§6), filtering (§9), interlacing (§8), compression (§10), all chunks (§11), APNG (§4.9, §11.3.6), error handling and error checking (§13.1, §13.2), rescaling, gamma, color, background and alpha in viewers (§13.12 to §13.16) | FR1, FR8, FR9, FR13 |
| GIF89a | blocks (§12 to §27), conventions (appendix D), interlacing (appendix E), LZW (appendix F); the looping application extension, which no standard has | FR2, FR12 |
| ITU-T T.81 with T.871 (JFIF), T.872 (printing systems: CMYK, YCCK and Adobe's marker), T.83 (compliance) | markers and syntax (annex B), Huffman and arithmetic coding (annexes C, D), sequential, progressive, lossless and hierarchical modes (annexes F, G, H, J), dequantization and IDCT (annex A) | FR3, FR13 |
| RFC 9649, RFC 6386 | WebP's container, animation and canvas assembly, alpha, lossless bitstream; VP8's key frames | FR4 |
| AVIF 1.2, HEIF and MIAF (ISO/IEC 23008-12, 23000-22), ISOBMFF (ISO/IEC 14496-12), AV1-ISOBMFF | items, properties, layered items, sequences, auxiliary and derived items, alternatives, brands, required boxes; not what DEC-10 names | FR5 |
| ISO/IEC 18181-1 to -4 | JPEG XL's codestream, file format, conformance and reference software | FR16 |
| Microsoft's documentation (`win32-docs`, `sdk-api`): `BITMAPFILEHEADER`, `BITMAPINFOHEADER`, `BITMAPV4HEADER` and `BITMAPV5HEADER`, and the file structures of icons and cursors | every header and compression browsers accept | FR6 |
| Exif (CIPA DC-008, edition 2024), ICC.1, XMP, CIPA DC-007 (multi-picture), ISO 21496-1 (gain maps) | where each format keeps them, and what of them changes pixels or sizes | FR7, FR13 |
| MIME Sniffing | the image type patterns (§6.1), sniffing in an image context (§8.2) | FR11 |
| HTML | preparing an image for presentation (§4.8.4.3.6), images as sources of a canvas (§4.12.5.1.9), serializing bitmaps to a file (§4.12.5.5), `ImageBitmap` (§8.11.2) | FR7, FR12, FR14 |
| CSS Images 3 and 4, CSS Color 4 | `image-orientation`, `image-resolution`; the color space of tagged and untagged images | FR7, FR13 |
| ITU-T H.273 | code points of primaries, transfer functions, matrix coefficients and range | FR13 |
| WebCodecs | `ImageDecoder`: tracks, frames, `completeFramesOnly`, `desiredWidth`, `colorSpaceConversion` | FR8, FR12 |

Of these, HEIF, MIAF, JPEG XL, gain maps and T.83 are sold. What a sold standard says MUST be read from its text, or from its reference software where the license allows (spec 003 FR14), and the code MUST say which of the two it follows.

## The shape in Lean

What the other lanes code against (spec 006 FR5); this section follows the code in the same commit.

**What is there.** How values stand in bytes is a `Raster.Layout`, for every format (FR18). A format's tables, fields, formulas and code are in `Images.Gen.<Format>`, generated, under the names of its text, and what is written from its sentences is in `Images.<Format>`:

```lean
namespace Raster

/-- A form of bytes: which values it has, the bytes of each, and what is read. `.own` ends by itself, and `.rest` goes to the end. -/
structure Layout (e : Extent) (α : Type) where
  fits : α → Bool
  write : α → ByteArray
  read (data : ByteArray) (i stop : Nat) : Option (α × Nat)
  -- and two laws: what is written is read, and what is read is written the same

theorem Layout.of_iff (l : Layout e α) : l.of data = some x ↔ l.fits x ∧ l.write x = data
def Layout.readAt (l : Layout e α) (data : ByteArray) (i stop : Nat) : Option (α × Nat)   -- at a place that a file names; none behind its end

namespace Images.Gen.Png        -- PNG 3

structure IHDR where (width height bitDepth colorType compressionMethod filterMethod interlaceMethod : Nat)
def IHDR.layout : Layout .own IHDR                      -- and so for the data of every chunk that the text defines
inductive ChunkData where | IHDR (data : IHDR) | …
def ChunkData.layout (chunkType : ChunkType) (colorType : Nat) : Layout .rest ChunkData
def FilterType.recon : FilterType → (x a b c : UInt8) → UInt8
def criticalChunks : List (Images.Png.Rule ChunkType)   -- the rules of the order of chunks, as data

namespace Images.Png

def chunks (file : ByteArray) : Option (List (Chunk × Option ChunkData))
def broken (rules : List (Rule T)) (types : List (Option T)) : List T

structure Header where (width height : Nat) (type : ImageType) (bitDepth : Nat) (interlaced : Bool)
structure Pixel where (red green blue alpha : Nat)      -- by the depth of the image, not multiplied by alpha
structure Image where (header : Header) (palette : Array PLTE.Entry) (transparency : Option tRNS) (scanlines : ByteArray)
def Image.pixel (image : Image) (x y : Nat) : Pixel

/-- What a decoder has of any bytes: the chunks that count, and every problem with the number of its chunk. -/
structure Reading where (known : Option Known) (chunks : Array ChunkData) (problems : Array Problem) …
inductive Stopped where | atEnd | needsInput | fatal
def read (file : ByteArray) : Reading × Stopped
def Reading.static? : Reading → (limits : Limits := {}) → Option Decoded   -- the image, as far as it is there; none beyond a limit
def Reading.animation? : Reading → Stopped → Option Animation
def Animation.play : Animation → (width height : Nat) → List (Buffer × Rat)   -- what each frame shows, and for how long
def Reading.colorSpace? (r : Reading) (isUnderstood : ChunkType → Bool) : Option ColorSpace   -- by the chunk that has precedence
def Reading.texts : Reading → List Text
def conforms (file : ByteArray) : Bool                  -- by the whole of a file, not as a decoder comes to know it

/-- What an encoder is free to choose: how to compress, the filter types, the sizes of the chunks. -/
structure Encoder where (compress : ByteArray → ByteArray) (filters : Header → ByteArray → Nat → FilterType) (part : Nat)
def Image.encode (image : Image) (encoder : Encoder) (others : List ChunkData) : ByteArray
/-- A reference image (PNG 3 §4.2), and the PNG image for it by the color type, the depth and the scaling that an encoder chooses. -/
def Reference.represent (r : Reference) (c : Choice) : Option Represented
```

AVIF is in `Heif`, on the boxes of `Mp4` and the pictures of `Codecs.Av1`:

```lean
namespace Heif

structure File where (brands : FileType) (around : Around) (items : Except Stop Source) (movie : Option Movie) …
def open_ (file : ByteArray) (profile : Profile := .text) (limits : Limits := {}) : Except Stop File

/-- What somebody asks for: whatever is there first, a picture, a sequence, or one by its number; and what they get. -/
inductive Asked where | any | still | moving | item (id : Nat) | track (id : Nat)
inductive Chosen where | item (id : Nat) (own : Item) | sequence (id : Nat) (own : Sequence)
def File.choose (f : File) (asked : Asked) : Except Stop Chosen      -- or why there is nothing to see
def File.ofElement (f : File) : Asked                               -- what an image element asks for

def Item.picture (own : Item) : Raster.Picture                      -- planes with their alpha, and what their numbers mean
def Sequence.parts (own : Sequence) : List Part                     -- the samples one after the other, and for how many seconds
/-- The picture of a sample. The state has the decoders, so that the next sample needs only its own bytes. -/
def Sequence.picture (own : Sequence) (around : Around) (limits : Limits) (sample : Nat) (s : State) : Except NoTrack (Item × State)
```

**What comes**, on the types for pixels of spec 065 FR11:

```lean
namespace Images

inductive Format where | png | gif | jpeg | webp | avif | jxl | bmp | ico
/-- By the bytes themselves, as the profile does it (FR11); `none` while they are too few, or no format's. -/
def sniff (profile : Profile) (bytes : ByteArray) (complete : Bool) : Option Format

inductive Orientation where   -- Exif's 1 to 8
  | topLeft | topRight | bottomRight | bottomLeft | leftTop | rightTop | rightBottom | leftBottom

structure Header where
  (width height : Nat) (orientation : Orientation) (density : Option (Nat × Nat))
  (space : Raster.Space) (bitDepth : Nat) (hasAlpha : Bool)
  (animated : Bool) (plays : Option Nat)   -- `none`: without end

structure Frame where
  (pixels : Raster.Bitmap)      -- composited with the frames before it, before orientation
  (duration : Rat)              -- seconds, as the file says
  (complete : Bool)

inductive End (ε : Type) where
  | done | needsInput | error (e : ε) | limit (l : Limit)

structure Decoded where
  (header : Option Header) (frames : List Frame) (default : Option Frame) (gainMap : Option GainMap)
  (metadata : Metadata) (ended : End Error) (used : Nat)

/-- What the profile's decoder has after these pieces have arrived, `complete` when no more will. -/
def decode (profile : Profile) (format : Format) (pieces : List ByteArray) (complete : Bool) : Decoded

/-- The files that a canvas may write for a bitmap (FR14). -/
def Encoding (type : MimeType) (quality : Option Rat) (bitmap : Raster.Bitmap) (file : ByteArray) : Prop
```

## Requirements

- **FR1 — PNG and APNG.**
  - *Structure*: the signature; chunks with their length (at most 2³¹ − 1), type and CRC; the order and the number of each chunk (the standard's table 7); critical, private and reserved bits. A critical chunk that is not known MUST be an error, an ancillary one MUST be skipped.
  - *Image*: `IHDR` (sizes from 1 to 2³¹ − 1, the fifteen pairs of color type and bit depth, the methods); `PLTE` (at most 2 to the bit depth entries, its color types); `IDAT` as one zlib stream (spec 062) whatever the borders of its chunks, bytes after it ignored; the five filters on bytes; Adam7 with its empty passes; an index beyond the palette, which the third edition makes opaque black; `IEND`.
  - *Transparency*: `tRNS` for color types 0, 2 and 3, its high bits masked, compared at full depth before any reduction, missing entries opaque.
  - *Color*: `cICP`, `iCCP`, `sRGB`, and `cHRM` with `gAMA`, in this order of priority; a `gAMA` of zero ignored; `mDCV` and `cLLI`; `sBIT`.
  - *The rest*: `eXIf` (FR7), `bKGD` (not used where there is another background), `pHYs`, `hIST`, `sPLT`, `tIME`, `tEXt`, `zTXt` and `iTXt` MUST be parsed with their errors, and MUST NOT change pixels unless the profile's decoder lets them.
  - *APNG*: `acTL` before `IDAT`; `fcTL` with its sequence numbers, region inside the canvas, delay (a denominator of 0 is 100), the operations of disposal and blending, the first frame's `previous` taken as `background`; `fdAT`; the default image as first frame or outside the animation; what frames inherit. Out of order or missing chunks and a wrong number of frames MUST end the animation as the standard and the profile say, showing the default image.
- **FR2 — GIF.** The header of either version; the logical screen with its color table, background index and aspect ratio; image descriptors with local color tables, interlacing in four passes, frames that reach beyond the screen; LZW with its clear and end codes, the deferred clear code when the table is full, code sizes from 2 to 8 and what decoders do with others (spec 062); sub-blocks; the graphic control extension (disposal methods 0 to 7, transparent index, delay, user input), whose effect ends with the next image; comment, plain text and application extensions, the looping ones (`NETSCAPE2.0`, `ANIMEXTS1.0`) included; a missing trailer, missing color tables, too few or too many pixels, codes beyond the table: each MUST be decoded as GIF89a says, and as the profile's decoder does where GIF89a says nothing or is not followed.
- **FR3 — JPEG.**
  - *Syntax*: every marker of T.81's table B.1, with the ranges of tables B.2 to B.10: `SOF0` to `SOF15`, `DHT`, `DAC`, `DQT`, `DRI` with `RST0` to `RST7`, `SOS`, `DNL`, `DHP`, `EXP`, `APP0` to `APP15`, `COM`, `TEM`; fill bytes and stuffed zeros; tables that change between scans; sampling factors from 1 to 4; one to four components, interleaved or not; partial minimum coded units at the edges; a height of zero with `DNL`.
  - *Entropy coding*: Huffman, baseline and extended, and progressive with spectral selection and successive approximation, MUST be decoded exactly. Arithmetic coding, 12-bit samples, lossless and hierarchical frames MUST be decoded for a profile that decodes them, and refused as the profile refuses them otherwise.
  - *Reconstruction*: the dequantization is exact. The inverse DCT, chroma upsampling, smoothing of blocks in incomplete progressive images, and decoding at a reduced size MUST be each profile's decoder's, bit for bit, and an allowed set within the accuracy of T.83 for a profile whose decoder is not known (spec 001 FR13).
  - *Color* (FR13): JFIF, Adobe's `APP14` with its transform, and what decoders conclude from component identifiers when both are missing; gray, Y′CbCr, RGB, CMYK and YCCK, inverted as Adobe writes them.
  - *Damage*: a bad code, a missing or wrong restart marker, an early end, extra data, tables that are missing, and a second image in the file MUST give what the profile's decoder gives.
- **FR4 — WebP.** RFC 9649 whole: the RIFF container with its sizes and padding, `VP8 `, `VP8L`, `VP8X` with its flags, `ALPH` (four filters, both compressions, what decoders do with preprocessing), `ICCP`, `ANIM`, `ANMF`, `EXIF`, `XMP `, unknown chunks, chunks out of order, data after the end, and the limits of canvas and frames; canvas assembly with blending, disposal and the background color; the lossless bitstream with its four transforms, fourteen predictors, color cache, prefix codes and meta prefix codes, distance map and every error; and VP8's key frames as RFC 6386 decodes them (header, segments, both loop filters, partitions, coefficients, prediction at the edges, both inverse transforms). Conversion of lossy images to RGB with its chroma upsampling, dithering and rounding MUST be the profile's decoder's.
- **FR5 — AVIF.** The boxes of AVIF §9.1 in their versions, with ISOBMFF's sizes, `iloc`'s construction methods and extents, `idat` and `mdat`; brands and how a file is recognized; coded items (`av01`), derived items (`grid`, HEIF's `iovl` and `iden`, `tmap`, and `sato`, the sample transform, whose expressions MUST be evaluated as §4.2.3 says); the properties `av1C`, `ispe`, `pixi`, `colr`, `pasp`, `auxC`, `clap`, `irot` and `imir` in this order of transformation, `clli`, `a1op`, `lsel` and `a1lx`; an essential property that is not known, which excludes its item; references `auxl`, `dimg` and `prem`; the group `altr`; alpha as auxiliary images, premultiplied or not, of another size or depth; the short form of a file with one picture (`mini`, HEIF's Annex O); layered images shown progressively; image sequences with their track, timing, edit list and repetition; monochrome, all chroma formats and siting, 8, 10 and 12 bits, film grain. AV1's frames decode through spec 068. What no browser does with such a file is left out by DEC-10. Each constraint a file breaks MUST be refused or let through as the profile's decoder does.
- **FR6 — BMP, ICO and CUR.** Every variant that browsers accept: the headers of 12, 16 to 64, 40, 52, 56, 108 and 124 bytes; 1, 2, 4, 8, 16, 24 and 32 bits; no compression, RLE4, RLE8, RLE24, OS/2's Huffman, bit fields with and without alpha; top-down rows; masks of any width; color tables too short or too long; the color spaces and embedded profiles of versions 4 and 5; alpha that is zero everywhere; run-length data with deltas, early ends and overruns; bitmap arrays (`BA`); icon directories, sizes of 256 written as 0, entries that hold a BMP with its mask or a PNG, which entry is taken for which size, and a cursor's hot spot. The rules no document gives MUST be the profile's decoder's.
- **FR7 — Metadata.** What each container keeps, and where, MUST be found as its standard says: Exif in `APP1`, `eXIf`, `EXIF`, an `Exif` item or box; ICC profiles in the numbered pieces of `APP2`, `iCCP`, `ICCP`, `colr`, JPEG XL's codestream, BMP's version 5; XMP; gain maps (FR13). From Exif, orientation (0x0112), resolutions (0x011A, 0x011B, 0x0128) and pixel dimensions (0xA002, 0xA003) MUST be read in both byte orders, with bad offsets, types and counts handled as the profile does. HTML's density-corrected natural size MUST follow its steps, and `image-orientation` and `image-resolution` CSS Images'; where a format has its own orientation (`irot` and `imir`, JPEG XL's header), it wins over Exif as its standard says.
- **FR8 — Partial data.** What an image shows while its bytes arrive MUST be what the profile's decoder shows for the bytes received so far, with the arrival of bytes as choices of the network (spec 020 FR9). Interlaced PNG and GIF (whether a pixel stands for its block), progressive JPEG (which scans, which smoothing), layered AVIF, JPEG XL's passes, rows of a sequential image, frames of an animation, and the moment the size is known, are covered. Where the result depends on how the bytes were divided and not only on how many came, the pieces MUST be a parameter.
- **FR9 — Limits and errors.** Decoders MUST be total and structural, with width, height, pixels, frames, chunks, boxes, scans, memory and decompressed size as named limits (spec 011 FR8), and each profile's own limits as profile parameters (for example Chromium 159 stops a progressive JPEG after 100 scans, a PNG or GIF at a million pixels a side, and a JPEG XL file at 2³⁰ samples). Every malformed input MUST be decoded, cut short or refused exactly as the profile's decoder does, and the outcome MUST say which: complete, partial with what is shown, or broken. No input MAY read outside its bytes, and a theorem MUST state that decoding a longer prefix never reads less.
- **FR10 — Conformance.** These suites MUST decode to what their reference decoders or their reference images give:

  | Suite | What of it | For |
  |---|---|---|
  | PngSuite (`PngSuite-2017jul19.tgz`) | all: basic, interlaced, odd sizes, background, transparency, gamma, filtering, palettes, ancillary chunks, chunk order, zlib levels, corrupted files | FR1, FR9 |
  | libpng | `contrib/testpngs` with `badpal` and `crashers`; `contrib/pngsuite` | FR1, FR9 |
  | WPT | `png` (`apng`, `errors`, `progressive`, `support`), `apng`, `gif`, `avif`, `jpegxl`, `mimesniff/media`, `mimesniff/sniffing`, `density-size-correction`, `css/css-images/image-orientation`, `html/semantics/embedded-content/the-img-element`, `webcodecs` (`image-decoder*` and its `four-colors*` images) | FR1, FR2, FR5, FR7, FR8, FR11, FR12, FR16 |
  | libjpeg-turbo; ITU-T T.83's test data, which is sold with its text, if it can be had | `testimages` with the checksums of its tests for every IDCT, sampling and scale | FR3 |
  | libwebp-test-data | `vp80-00-comprehensive-001` to `-017`, `vp80-01-intra-*` to `vp80-05-sharpness-*`, `lossless_vec_1_*`, `lossless_vec_2_*`, `alpha_*`, `bad_palette_index`, with `libwebp_tests.md5` | FR4 |
  | av1-avif; libavif | `testFiles/{Apple,Link-U,Microsoft,Netflix,Xiph}`; `tests/data` with `goldens` and `io` | FR5, FR13 |
  | libjxl's conformance repository | `testcases`, by the lists `main_level5.txt` and `main_level10.txt`, within the bounds of ISO/IEC 18181-3 | FR16 |
  | BMP Suite 2.8 | `g` (good), `q` (questionable), `b` (bad), `x` | FR6 |
  | Firefox's reference tests, the tests of the crate `image`, Wuffs' sums | every image that has a picture or a sum beside it, or that is to show nothing | FR1 to FR6 |
  | `jpeg-decoder` | `tests/reftest/images` with their pictures | FR3 |
  | exif-orientation-examples | `Landscape_0` to `_8`, `Portrait_0` to `_8` | FR7 |
  | GIFs of every feature and defect of FR2 | made here, since pygif's suite is under the LGPL | FR2 |

  `cargo xtask differential <browser> --images` MUST generate files of every format with every feature, damage them, and compare the decoded pixels, sizes, frames and outcomes with each browser's, read through a canvas with color management as the profile sets it, and through `ImageDecoder` where the browser has it.
- **FR11 — Which decoder.** The format MUST be found from the bytes by MIME Sniffing's image patterns and by what each profile adds (AVIF's brands, both signatures of JPEG XL, `BA`, cursors as icons), with how many bytes it waits for, what it does with the `Content-Type` header, the `type` attribute and `X-Content-Type-Options`, and which formats it refuses.
- **FR12 — Animation.** Which frame shows at each time MUST follow from the frames' durations, the number of plays and the profile's rules: the least duration (Chromium 159 shows a frame of 10 ms or less for 100 ms), whether a count of loops counts plays or repetitions, what shows after the last play, what happens to frames that come late, to frames whose decoding fails, and to images that are not on screen. Drawing an animated image on a canvas or into an `ImageBitmap` MUST take the default image, or the first frame if there is none, as HTML says; `ImageDecoder` MUST give every frame with its timestamp and duration.
- **FR13 — From samples to colors.** Decoded samples MUST become pixels of a `Raster.Bitmap` with the profile's arithmetic: matrix coefficients in full and narrow range (BT.601, BT.709, BT.2020, identity, YCgCo and its reversible forms), chroma upsampling and siting, CMYK by profile or by the decoder's formula, gray, palettes, depths above 8 bits kept or reduced and how (rounded, or the low byte dropped), premultiplication, and rounding. An embedded profile, `cICP`-like code points or gamma MUST be applied through spec 065 FR5 and FR14, and an image without any taken as sRGB; whether that happens while decoding or while drawing is the profile's. PQ and HLG images, their light level metadata, and gain maps (in JPEG with multi-picture or ISO metadata, AVIF's `tmap`, JPEG XL's `jhgm`) MUST be combined for the headroom of the output as ISO 21496-1 and the profile say.
- **FR14 — Encoding.** The files that `toDataURL`, `toBlob` and `convertToBlob` give MUST be a choice among the files HTML allows (§4.12.5.5): the types a profile supports, PNG for all others; no alpha over black for JPEG; the bitmap's color space as an embedded profile, or converted to sRGB; the bit depth that keeps most; `quality`. A PNG MUST decode to the bitmap's pixels, a lossy file to pixels within a stated tolerance for its quality. A profile MAY pin its browser's encoders so that the bytes are exact, and MUST state its default quality.
- **FR15 — Profiles.** Each profile MUST state for its pinned browser, per format: the decoder, its revision and build options, the switches in force (Chromium 159 has two JPEG decoders and two ICO decoders), whether SIMD changes any result, the reduced sizes and planes it decodes to, all limits of FR9, all choices of FR2 to FR14, and formats that only its platform decodes (HEIC, TIFF or PDF in a browser of a closed platform), which are compared and never transcribed. Each entry MUST name the file and function it follows, or say how it was measured.
- **FR16 — JPEG XL.** For the profiles that ship it (the pinned Chromium 159 decodes it with its default switches), ISO/IEC 18181 MUST be decoded: the bare codestream and the container with `jxlc`, `jxlp`, `jxll`, `jxli`, `Exif`, `xml `, `jumb`, `brob`, `jbrd` and `jhgm`; the image header (sizes, bit depths, integer and floating-point samples, orientation, preview, animation, extra channels, color encoding or compressed ICC profile, tone mapping); frames (blend modes, references, crops, durations, passes, permuted groups, upsampling); entropy coding with its histograms, clusters and LZ77; Modular mode with its trees, predictors and transforms (reversible color, palette, squeeze); VarDCT with every transform size, chroma from luma and adaptive quantization; XYB; patches, splines and noise; both restoration filters; levels 5 and 10. Lossless images MUST be exact; others MUST be the profile's decoder's, or within the bounds of part 3 where it is not known. The JPEG file that `jbrd` describes MUST be rebuilt byte for byte.
- **FR17 — Theorems.** It MUST be proved that each filter of PNG and each reversible transform of WebP and JPEG XL is undone by its inverse; that decoding the files of FR14's PNG encoder gives the bitmap back; that every decoder's output has the size its header says; and that what decoding gives for all bytes does not depend on their division into pieces, for the formats where that is so. Theorems SHOULD bound the difference between a profile's IDCT and the exact one.
- **FR18 — The texts, read whole.** Every text of the table above that is pinned MUST be read whole by a reader, before anything is written from it (spec 002 FR18): every table, field, formula and piece of code of it becomes Lean, or is left out with a reason that is listed. What is read MUST be printed back and be the same, what the reader doesn't know MUST be refused, and the change of any word of what is read MUST be noticed (`cargo xtask gen --check`, spec 003 FR8). How values stand in bytes MUST be a `Raster.Layout`: it reads a value exactly from the bytes that it writes for it, which is proved once for the type and holds for every structure. A layout is only about form; what a text asks of the values besides ("0 is not a valid value") is a definition of its own, so that a reader can tell what is no such structure from what is one with a value that is not allowed. Examples that a text prints MUST be run. What a comment or a page quotes MUST be in the section that it names, and a mistake of a text MUST have its page, with what a report of it would say. Where a text says a thing twice and the two disagree, the place that defines it is read and the other one is held to what it prints (DEC-8); where only a correction helps, it MUST have its entry in `DIFFERENCES.md`. The units of a page are its tables, its pieces of code and its paragraphs (spec 004 FR25): one is done when each of its sentences is read, or quoted by the library where it does what it says. A text that is cited by its numbers only (spec 003 FR14) MUST be read in the same way when the library is built, and one that is sold in a library of its own (DEC-6).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | the examples and rules of the text: `Images.PngTablesTest.a_file_is_its_chunks`, `Images.PngTablesTest.data_depend_on_the_color_type`, `Images.PngTablesTest.texts_and_entries_are_whole`, `Images.PngTablesTest.chunk_types_are_letters`, `Images.PngTablesTest.property_bits_are_as_drawn`, `Images.PngTablesTest.animations_are_in_order`, `Images.PngTablesTest.rules_refuse_what_is_against_them`, `Images.PngTablesTest.advice_is_no_rule`, `Images.PngTablesTest.a_header_says_what_data_are`, `Images.PngTablesTest.srgb_is_ccir709`, `Images.PngTablesTest.zlib_is_that_of_its_standard`; pixels: `Images.PngTest.passes_are_those_of_the_examples`, `Images.PngTest.small_images_have_empty_passes`, `Images.PngTest.replication_is_that_of_the_example`, `Images.PngTest.a_file_has_its_pixels`, `Images.PngTest.viewers_are_told`, `Images.PngTest.samples_go_to_the_frame_buffer`, `theorem Images.Png.Reference.reference_represent`, `theorem Images.Png.Reference.exists_represent`; animations and whole files: `Images.PngAnimationTest.frames_are_drawn_and_disposed_of`, `Images.PngAnimationTest.files_conform_or_not`; `suite images/png` | conformance, unit, proof |
| FR2 | `Images.GifTest.images_come_back`, `Images.GifTest.rows_come_in_four_passes`, `Images.GifTest.graphics_are_disposed_of`, `Images.GifTest.blocks_are_passed_over`, `Images.GifTest.frames_have_an_end`, `Images.GifTest.tables_go_from_file_to_file`, `Images.GifTest.texts_are_drawn_in_cells`, `Images.GifTest.files_can_be_cut`, `Images.GifTest.files_break_rules`, `Images.GifTest.versions_have_an_order`, `Images.GifTest.files_are_put_together`, `Images.GifTest.an_encoder_says_what_there_is`, `Images.GifTest.nothing_follows_the_end`, `Images.GifTest.terminals_are_asked`, `Images.GifTest.files_say_how_often_they_are_played`, `Images.GifBrowserTest.small_files_are_shown_as_by_each_browser`; `suite images/gif`; `TODO gif_defects_match_profile` | unit, conformance, differential |
| FR3 | `Images.JpegTest.encoder_does_the_steps_of_table_K_7`, `Images.JpegTest.decoder_does_the_steps_of_table_K_8`, `Images.JpegTest.codes_are_those_of_annex_K`, `Images.JpegFilesTest.baseline_pictures_come_back`, `Images.JpegFilesTest.sequential_pictures_come_back`, `Images.JpegFilesTest.progressive_pictures_come_back`, `Images.JpegFilesTest.lossless_pictures_come_back_exactly`, `Images.JpegFilesTest.hierarchical_pictures_come_back`, `Images.JpegFilesTest.damaged_files_have_problems`, `Images.JpegFilesTest.frames_go_together_by_annex_J`, `Images.JpegFilesTest.expansions_are_where_they_belong`, `Images.JpegFilesTest.frames_have_the_size_of_their_components`, `Images.JpegFilesTest.components_of_all_factors_grow`, `Images.JpegFilesTest.components_grow_by_a_later_number_of_lines`, `Images.JpegFilesTest.scans_have_a_point_transform_each`, `Images.JpegFilesTest.rows_say_how_many_lines_there_are`, `Images.JpegFilesTest.small_pictures_are_what_they_say`, `Images.JpegFilesTest.jfif_files_are_told`, `Images.JpegFilesTest.files_for_printing_are_told`; libjpeg-turbo's decoder: `Images.JpegBrowserTest.files_have_the_pixels_of_libjpeg_turbo`, `Images.JpegBrowserTest.tables_are_refused`; what browsers show: `Images.JpegBrowserTest.small_files_are_shown_as_by_each_browser`; `suite images/jpeg`; `TODO idct_per_profile_matches` | conformance, differential, unit |
| FR4 | `Images.WebpTest.images_come_back`, `Images.WebpTest.modes_come_back`, `Images.WebpTest.functions_are_the_ones_of_the_text`, `Images.WebpTest.values_are_those_of_table_4`, `Images.WebpTest.distances_name_neighbors`, `Images.WebpTest.wrong_data_say_why`, `Images.WebpTest.alpha_values_come_back`, `Images.WebpTest.files_come_back`, `Images.WebpTest.animations_are_drawn`, `Images.WebpTest.pixels_are_blended`, `Images.WebpTest.files_say_what_is_wrong`, `Images.WebpTest.files_break_rules`; `suite images/webp`; `TODO webp_pictures_match_profile` | unit, conformance |
| FR5 | `Heif.ReadTest.alternatives_are_tried`, `Heif.ReadTest.hidden_items_are_not_shown`, `Heif.ReadTest.images_are_seen_through`, `Heif.ReadTest.images_are_computed`, `Heif.ReadTest.samples_have_a_range`, `Heif.ReadTest.descriptions_are_known`, `Heif.SequenceTest.sequences_are_shown`, `Heif.SequenceTest.galleries_have_all_pictures`, `Heif.SequenceTest.fragments_have_pictures`, `Heif.SequenceTest.light_is_that_of_the_stream`; `TODO suite images/avif` | unit, conformance |
| FR6 | `Images.BmpTest.examples_expand_as_shown`, `Images.BmpTest.redbrick_is_read`, `Images.BmpTest.redbrick_has_its_places`, `Images.BmpTest.rows_have_their_sizes`, `Images.BmpTest.pictures_come_back`, `Images.BmpTest.masks_say_what_bits_mean`, `Images.BmpTest.steps_are_drawn`, `Images.BmpTest.files_can_be_cut`, `Images.BmpTest.files_break_rules`, `Images.BmpTest.colors_have_a_meaning`, `Images.BmpTest.colors_have_an_order`, `Images.BmpTest.pictures_stand_inside`, `Images.BmpTest.icons_come_back`, `Images.BmpTest.masks_are_beside_alpha_values`; what browsers show: `Images.BmpTest.browsers_read_more_headers`, `Images.BmpTest.browsers_round_in_three_ways`, `Images.BmpTest.browsers_end_pictures_in_three_ways`, `Images.BmpTest.browsers_choose_an_entry`; `suite images/bmp` | unit, conformance |
| FR7 | texts of PNG: `Images.PngTest.texts_are_read`, `Images.PngTest.methods_of_texts_that_are_not_compressed_are_ignored`, `Images.PngTest.texts_are_written`; Exif by its standard: `theorem Images.ExifTest.first_rows_and_columns_are_on_their_sides`, `Images.ExifTest.structures_are_read`, `Images.ExifTest.sizes_go_with_the_resolution`, `Images.ExifTest.segments_have_a_name`, `suite images/examples`; and as browsers read it in JPEG and PNG files: `Images.ExifTest.browsers_have_their_ways`, `Images.JpegBrowserTest.elements_have_the_size_that_exif_says`, `suite images/jpeg` (the way up, the size by a resolution and the parts of an ICC profile are among its cases in `tests/profiles/jpeg/`), `suite images/png`; `TODO orientation_and_density_cases` for the other formats | unit, conformance |
| FR8 | PNG: `Images.PngTest.images_fade_in`, `Images.PngPlacesTest.damaged_image_data_stay`, `Images.PngPlacesTest.images_need_their_data`, `theorem Images.Png.png_grows`, `Images.PngBrowserTest.interlaced_pictures_that_are_cut_are_filled`; `TODO partial_images_match_profile` | unit, differential |
| FR9 | PNG: `Images.PngChunksTest.a_file_that_is_cut_needs_more`, `Images.PngChunksTest.chunks_that_are_wrong_are_named`, `Images.PngPlacesTest.places_and_sizes_are_looked_at`, `Images.PngPlacesTest.places_are_those_of_all_rules`, `Images.PngPlacesTest.values_are_looked_at`, `Images.PngChunksTest.suggested_palettes_can_be_damaged`, `Images.PngChunksTest.problems_of_image_data_are_named`, `Images.PngChunksTest.frame_data_are_used_without_their_check_value`, `Images.PngChunksTest.images_stay_within_limits`, `Images.PngAnimationTest.problems_of_animations_are_named`, `Images.PngAnimationTest.animations_end_at_a_damaged_frame`, `Images.PngAnimationTest.animations_go_on_behind_an_index_without_a_color`, `Images.PngAnimationTest.animations_have_their_number_of_frames`, `theorem Images.Png.png_grows` (a longer prefix never reads less), `Images.PngBrowserTest.small_files_are_shown_as_by_each_browser`, `Images.PngColorTest.colors_are_those_of_each_browser`; GIF: `Images.GifTest.files_can_be_cut`, `Images.GifBrowserTest.files_without_an_image_are_refused_or_empty`; JPEG: `Images.JpegBrowserTest.room_is_for_what_data_bring`, `Images.JpegBrowserTest.small_files_are_shown_as_by_each_browser`; `TODO malformed_images_match_profile`; `TODO images_stop_at_a_limit` | differential, unit |
| FR10 | `TODO xtask differential chromium --images` | differential |
| FR11 | `TODO sniffing_table_cases`; `TODO sniffing_matches_profile` | unit, differential |
| FR12 | PNG: `Images.PngAnimationTest.frames_are_drawn_and_disposed_of`, `Images.PngAnimationTest.animations_end_at_a_damaged_frame`, `Images.PngAnimationTest.animations_go_on_behind_an_index_without_a_color`, `Images.PngAnimationTest.animations_go_on_behind_wrong_data`, `Images.PngAnimationTest.first_frames_are_shown_when_they_are_damaged`, `Images.PngAnimationTest.the_last_control_in_front_of_the_image_counts`, `Images.PngBrowserTest.small_animations_are_played_as_by_each_browser`; GIF: `Images.GifTest.frames_have_an_end`, `Images.GifBrowserTest.small_files_are_shown_as_by_each_browser`; `TODO animation_timeline_cases`; `TODO animations_match_profile` | unit, differential |
| FR13 | PNG: `Images.PngTest.the_first_color_chunk_counts`, `Images.PngColorTest.colors_are_those_of_each_browser`; gain maps: `Heif.GainTest.numbers_are_read`, `Heif.GainTest.maps_count_by_the_headroom`, `Heif.GainTest.light_is_multiplied`, `Heif.GainTest.maps_have_other_sizes`, `Heif.GainTest.maps_are_applied`, `Heif.GainTest.gray_becomes_brighter`, `Heif.GainTest.one_component_is_for_all`, `Heif.GainTest.maps_that_say_nothing`, `Heif.GainTest.maps_go_with_their_picture`, `theorem Heif.Gain.Numbers.weight_ends`; `TODO samples_to_colors_cases` | unit, proof |
| FR14 | `theorem Images.Png.png_round_trip`, `theorem Images.Png.reference_round_trip`, `Images.PngTest.texts_are_written`, `Images.PngTest.editors_keep_what_is_safe`, `Images.PngAnimationTest.animations_are_written`; `TODO encoders_match_profile` | proof, unit, differential |
| FR15 | `TODO every_profile_entry_names_its_source` | unit |
| FR16 | what a codestream says before its samples: `JpegXl.HeaderTest.numbers_are_said_in_four_ways`, `JpegXl.HeaderTest.long_numbers_go_up_to_64_bits`, `JpegXl.HeaderTest.halves_have_no_infinity`, `JpegXl.HeaderTest.samples_stand_for_numbers`, `JpegXl.HeaderTest.profiles_come_from_commands`; its functions: `JpegXl.HeaderTest.edges_are_mirrors`, `JpegXl.HeaderTest.coefficients_go_back_and_forth`, `JpegXl.HeaderTest.weights_are_those_of_the_example`, `JpegXl.HeaderTest.cosines_go_there_and_back`, `JpegXl.HeaderTest.first_coefficients_are_averages`; modular images and files: `JpegXl.ModularTest.palettes_go_on_behind_their_end`, `JpegXl.ModularTest.squeezes_know_their_steps`, `JpegXl.ModularTest.frames_are_multiplied`, `JpegXl.ModularTest.streams_end_where_they_say`, `JpegXl.ModularTest.boxes_have_the_codestream`; JPEG files made again: `JpegXl.JpegTest.files_come_back`, `JpegXl.JpegTest.colors_come_back`, `JpegXl.JpegTest.others_have_none`, `JpegXl.JpegTest.shares_are_whole`; the small image in front, levels and gain maps: `JpegXl.GainTest.previews_come_first`, `JpegXl.GainTest.levels_are_kept`, `JpegXl.GainTest.maps_brighten`, `JpegXl.GainTest.maps_turn_with_images`, `JpegXl.GainTest.light_is_that_of_the_code_points`, `JpegXl.GainTest.wrong_maps_are_told`; what is seen of a file: `JpegXl.ShowTest.inks_are_drawn`, `JpegXl.ShowTest.the_first_transparency_counts`, `JpegXl.ShowTest.frames_have_their_times`; `TODO suite images/jxl` | unit, conformance |
| FR17 | `theorem Images.Gen.Png.FilterType.recon_filt`, `theorem Images.Gen.Png.FilterType.filt_recon`, `theorem Images.Png.Header.reconstruct_filter` (PNG's filters), `theorem Images.Png.Header.sample_scanlines` (its samples and passes), `theorem Images.Png.Header.size_decompress`, `theorem Images.Png.png_round_trip` and `theorem Images.Png.reference_round_trip`, `theorem Images.Png.png_grows` (what more bytes change); `theorem Images.Webp.Transform.undo_apply`; `theorem JpegXl.ModularTest.unmixed_mixed` and `theorem JpegXl.ModularTest.unsqueezed_squeezed` (the reversible transforms of JPEG XL); `TODO theorem Images.decode_of_pieces` for the other formats | proof |
| FR18 | `xtask gen --check` (every file is what its text gives, every change of what is read is noticed, and every quotation is in its place); `theorem Raster.Layout.of_iff`, `theorem Raster.Layout.readAt_iff`, `theorem Images.Png.dataOf_iff`, `theorem Images.Png.datastream_iff`; `Raster.LayoutTest.numbers_have_two_orders`, `Raster.LayoutTest.fields_stand_inside_of_bytes`, `Raster.LayoutTest.parts_have_their_length`, `Raster.LayoutTest.fields_follow_one_another`, `Raster.LayoutTest.heads_have_several_parts`, `Raster.LayoutTest.places_are_inside_of_the_file`; the examples of PNG 3: `Images.PngTablesTest.mastering_displays_are_stored_as_printed`, `Images.PngTablesTest.two_rows_are_printed_otherwise`, `Images.PngTablesTest.a_mastering_display_is_its_examples`, `Images.PngTablesTest.light_levels_are_stored_as_printed`, `Images.PngTablesTest.code_points_are_read`; the reader: `a_page_is_printed_back`, `other_pages_are_refused`, `pages_have_sections`, `other_elements_are_refused`, `tables_have_cells`, `other_drawings_are_refused`, `fields_have_sizes`, `other_tables_are_refused`, `formulas_are_printed_back`, `formulas_are_lean`, `formulas_are_about_bytes`, `rules_say_where_chunks_stand`, `loops_are_lists`, `registrations_have_answers`, `units_are_read_or_left_out`, `marks_are_of_their_words`, `paragraphs_go_on_behind_a_page`, `titles_and_drawings_are_told_from_lines`, `drawings_have_fields`, `markdown_has_sections`, `other_markdown_is_refused`, `headers_are_read`, `formulas_are_read`, `structures_are_read`, `examples_are_read`; the generator: `names_are_words_of_the_text`, `structures_have_layouts`, `cases_have_layouts`, `lines_are_short`; `corrections_of_images_have_a_page_and_an_entry` | proof, unit |

## Decision log

### DEC-1 — Image loading formalized

vjeux, Dec 28 2026, 11:47 Paris: "Same for image loading...", after "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". Decoding was a choice in spec 023; it is now exact. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — Exact where the format says, the profile's decoder where it does not

The formats specify their bitstreams exactly, so decoding is exact; where a specification allows a range of results (JPEG's arithmetic), the engine's decoder pins it, and a tolerance applies only where the engine is not known. Coordinator's decision, Dec 28 2026.

### DEC-3 — Exhaustive, by the standards' tables of contents

vjeux, Dec 28 2026: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." The table of standards says where each part of each standard is. Which decoder is chosen, animation, the way from samples to colors, encoding, profiles, JPEG XL and theorems became requirements of their own (FR11 to FR17); the numbers of FR1 to FR10 did not change.

### DEC-4 — VP8's key frames in Codecs, sold standards from their reference software

WebP's lossy frames are VP8 key frames (RFC 6386), which spec 068 needs too, and `Codecs` cannot import `Images` (spec 003 FR2): they live in `Codecs`, and media writes them with the rest of VP8, first when images asks for them. HEIF, MIAF, JPEG XL, gain maps (ISO 21496-1) and ITU-T T.83's test data are sold; until vjeux says he wants them bought, their requirements are read from AVIF's own free text and from the permissively licensed reference decoders (libavif, CrabbyAvif, jxl-rs, libjxl, spec 003 FR14), and the code says which it follows. The raster-images lane's recommendations; coordinator's decision, Dec 28 2026.

### DEC-5 — Text first, with one type for how values stand in bytes

vjeux's words, as the coordinator relayed them when this lane began (Dec 29 2026): "make sure they are operating efficiently and translate from the spec first instead of the dance of building the code and have to map back after". So the units of each text are sorted by their form; the forms that are tables, fields, formulas and code are read by a program for all of the text at once and generated (FR18), what they mean is proved once for the form, and the rest is written sentence by sentence; suites and browsers come last, to measure. Most of what these formats say formally is which bytes stand for which values. `Raster.Layout` is the one type for that: `Raster` is the lowest library of `Images`, `Codecs` and ICC profiles, and imports nothing. It is a pair of functions with two laws and not only a parser, because a canvas writes files too (FR14), and because the laws are what makes a wrong field show. Offsets that lead to other bytes stay outside of the type: a table of offsets is a layout, and what one leads to is another. Agreed with raster-images and media, Dec 30 2026.

### DEC-6 — What is sold goes into libraries of their own

There are private copies of HEIF, MIAF, gain maps, and parts 1 to 3 of JPEG XL now (`[held]` in `xtask/coverage.toml`), so what they say is read from their texts, and no longer from reference software as DEC-4 had it. Each buyer gets a copy of their own, so nobody else can build what is generated from one. What is made from a sold text is therefore a library that nothing else imports (`JpegXl` beside `Images`, and the same for the boxes of HEIF and MIAF), and whoever uses `Images` without it gets the formats whose texts are free. Tooling's proposal, Dec 30 2026.

### DEC-7 — Who writes what is shared with codecs

`Images` and `Codecs` need the same boxes: ISO/IEC 14496-12's syntax description language is that of HEIF, MIAF, AVIF and AV1's binding. The images lane writes the one reader for it, since its formats need it first: the crate `boxes` of `Codecs` reads the classes of a text, `Raster.Sdl` in Lean reads and writes bytes by them, and `Mp4` in `Codecs` has the boxes that images and films share, with items and their properties. What films need beside that, tracks, samples and fragments, is media's, in the same library. VP8's key frames are media's, too, with the rest of VP8 (DEC-4). Agreed with media, Dec 30 2026, and changed on the same day, when it was media's to write the reader.

### DEC-8 — Where a text says a thing twice, the place that defines it is read

A table that defines a structure counts more than a sentence that names its fields again, and a rule more than an example that applies it. So where the two disagree nothing is corrected: the first is read, the second is held to what it prints, so that another edition is noticed, and `docs/spec-issues/` has a page. PNG 3 has three such places. Coordinator's decision, Dec 30 2026, as for the network protocols.

### DEC-9 — JPEG's flow charts are programs, and its sentences have numbers

T.81 defines its coders by flow charts, 71 of them, so each is read from what its page paints and becomes a Lean function, box by box, over the registers that the charts share. `words.txt` says what a box in words does, by the figure and the number of the box; nothing of the text itself is in the repository, for its publisher keeps the rights, but a number for the words, which changes when they do. The same holds for the paragraphs: `marks.txt` has for each its place, that number, and what it is here (`units::marks`), and `images-texts units` shows the words beside it for whoever reads. Annexes G and H draw no decoder for progressive scans and lossless frames and say that it reverses the encoder's steps, which is what `Images.Jpeg.Units` does. The images lane's decision, Dec 30 2026.

### DEC-10 — What is left out of AVIF, HEIF and MIAF

**The rule** (spec 006 DEC-16). A section counts when one of the three pinned browsers does what it says with its default settings, also when only one of them does. What none of them does is left out. `spec-data/scope.txt` has this section by section, each line with its reason, and `cargo xtask coverage` counts by it. Any line can go again: all of these texts are among the inputs.

**How it was asked.** On Dec 30 and 31 2026 a program of ours wrote 426 files, each with one feature of these texts, from pictures of four colors that libavif 1.4.0 had coded. An image element and a canvas of Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 showed them, and `ImageDecoder` gave the frames of the sequences. `tests/profiles/heif/` has what each file asks (`features.txt`: its name, the place in the texts, and what would show the feature) and what each browser gave. WebKit is the pinned Linux build here; Safari on a Mac also reads what its system reads, as HEIC. A property was asked twice: beside a picture, where it could change what one sees, and as one that a reader has to know, where whoever doesn't know it refuses the file. "No engine" below says that nothing changed in all three and that all three refused the second one. In doubt a section counts.

**What counts although not all of them do it.** Only Chromium: pictures laid on each other (`iovl`), a picture that is another one with more transformations (`iden`), sums and products of pictures (`sato`), gain maps (`tmap`), alternatives (`altr`), the short form (`mini`), and cutting (`clap`). Chromium and WebKit: grids (`grid`), layers (`lsel`, `a1op`), and HEVC's name for transparency. Chromium and Firefox: turning and mirroring (`irot`, `imir`), and how often a sequence is repeated.

**What no engine has:**

| Technology | What it is | Looked for, and found | Texts | Sentences |
|---|---|---|---|---|
| Pictures by other codecs | HEIC, which phones write, and the same with AVC, JPEG, VVC and EVC | Items of the types `hvc1`, `lhv1`, `avc1`, `jpeg`, `vvc1`, `evc1`, `j2k1` and `unci`, and the 61 files of HEIF's conformance suite: no engine | HEIF, Annexes B, E, H, L and M; MIAF 9, its profiles, and 8.1 to 8.5 and 8.7, which only they ask for, without 8.2.1 | 747 |
| Pictures by other pictures | One that is coded as the difference to others, and from which ones a finished one was made | references `pred`, `base` and `exbl`, property `rref`: no engine | HEIF 6.4.7, 6.4.9, 6.5.17, 10.2.4 and two sentences of 6.4.8 | 40 |
| The place of a picture on another one | Where a cut-out was | `rloc`: no engine | HEIF 6.5.7, and MIAF's sentence on it | 11 |
| Thumbnails | How large they are to be, and how many. That one is not taken for the picture is in | `thmb` beside a picture: no engine shows it | MIAF 6.4 and 7.3.3 | 8 |
| Larger and smaller | A picture that the file has scaled | `iscl`: no engine | HEIF 6.5.13 | 18 |
| Screens and light | On which screen a picture was made, and how bright the room was. How bright the picture gets (`clli`) is in: Chromium hands it on | `mdcv`, `cclv`, `amve`, `reve` and `ndwt` beside a picture with a high range, for 400 and for 4,000 nits: the same pixels, no engine. A file that has one of them as a property that a reader has to know is read all the same, as AVIF's table asks (9.1.2) | HEIF 6.5.15, 6.5.16, 6.5.36; Amendment 1, 6.5.44 and 6.5.45; three places in MIAF | 36 |
| Notes about a picture | When it was made, a description, a text for whoever can't see it, how the camera was set | `crtt`, `mdft`, `udes`, `altt`, `aebr`, `wbbr`, `fobr`, `afbr`, `dobr`, `pano`: no engine | HEIF 6.5.18 to 6.5.27 | 83 |
| Parts of a coded picture | Which bytes are which part, sets of layers, what is shown step by step | `subs`, `tols`, `prdi`, `sstr`: no engine | HEIF 6.5.28, 6.5.29, 6.5.37, 6.5.38 | 63 |
| Shows | How one picture goes over into the next, and when | `wipe`, `zoom`, `fade`, `splt`, `stpe`, `ssld`: no engine | HEIF 6.5.30 to 6.5.35 | 84 |
| Cameras and two eyes | Where a camera stood, its lens, and how two pictures become one with depth | `cmex`, `cmin`, `dadj`, `stag`: no engine | HEIF 6.5.39, 6.5.40; Amendment 1, 6.5.42 and 6.5.43 | 184 |
| Groups of pictures | Bursts, series with other exposures, albums, panoramas, pairs, pyramids. The group of alternatives is ISO/IEC 14496-12's, and in | 18 kinds of groups with a picture that is shown: no engine | HEIF 6.8, with both amendments; `ster` of AVIF | 251 |
| Depth | How far away each point is | A picture with a map of depth: no engine shows or uses it. In a sequence Firefox and WebKit take the map for transparency, which no text asks for | HEIF 6.9.2; two definitions of AVIF | 6 |
| Text and fonts | Letters on a picture as letters | An item of text: no engine | HEIF 6.10 | 65 |
| Notes in other formats | Exif, XMP, MPEG-7, IPTC and T.35 in these files, more than one box of notes, and addresses of items inside of a file. A page can't ask an image for them. That Exif turns no picture here is in | Exif with an orientation and with a density, XMP, XML, `meco`, `it35`, and `#item_ID=2` behind an address: no engine | HEIF 6.7, 8.2, 8.3 and Annex A; MIAF 7.3.10 and 7.6 in part; ISO/IEC 14496-12, 8.11.2, 8.11.7 to 8.11.10, 8.11.13 and 8.11.15 to 8.11.17 | 161 |
| More of the container | Brands in more than one box, and those of a track; groups of tracks; tracks that lie one over another; how fast a file is read, and which samples help with a jump; boxes that are compressed; items that a fragment changes, and those that are protected | `etyp`, `ttyp`, `trgr`, `pdin`, `stsh`, `stdp`, `padb`, `cslg`, a compressed `moov`, a `meta` in a fragment, `ipro`: no engine | ISO/IEC 14496-12, 5.3, 8.1.3, 8.3.4, 8.3.5, 8.6.1.4, 8.6.3, 8.16 and parts of 8.3.2, 8.3.3, 8.4.5, 8.11 and 8.15 | 211 |
| Sums | Whether the bytes of an item are still those that were written | A wrong sum in `mint`: no engine minds | HEIF 8.4 | 22 |
| More of sequences | Tracks that are turned or have thumbnails, what a frame needs of others, frames in fragments, playing backwards or after a pause, sound. Turning, fragments, the way back and pauses are written all the same, since other sentences that count need them | `tkhd`'s matrix, `thmb`, `refs`, `ccst` that is not there, `moof`, and edit lists with a pause, a part, another speed and the way back: no engine. Chromium and Firefox count the repetitions, which is in | HEIF 7.2.1, 7.2.3, 7.4, 7.5.2 and a part of 7.3; parts of MIAF 7.2.2, 7.4 and 8.6, and MIAF 7.5 | 91 |
| Brands that nobody goes by | What a file promises to have | `mif2`, `avio` and `MA1B` without `avif`: refused. `1pic`, `MiPr`, `MiAn`, `MiBu`, `MiAB`, `MiAC`, `MiCm` and `MA1A` beside it: no engine minds | HEIF 10.2.3 and 10.2.5; MIAF 10.2 to 10.6; AVIF 8 and two sentences of its 6 | 116 |
| Regions | A part of a picture with a note, and masks | items `rgan` and `mski`, property `mskC`: no engine | HEIF 11, with both amendments | 281 |
| Tiles that are fetched one by one | Huge pictures of which a reader loads what it shows, and small overviews. `grid` is in | item `tili`, properties `tilC` and `cexg`, reference `evir`: no engine | Amendment 1, 6.4.10 and 6.5.41; Amendment 2, 6.11 | 154 |
| Colors from another picture | A picture in 4:4:4 as one in 4:2:0 and what it lacks | item `cfen`: no engine | Amendment 1, 6.6.2.5 | 48 |
| Which tracks of sound belong together | | `prsl`, whose name is in none of the programs | ISO/IEC 14496-12, 8.15.4 | 47 |
| Kinds of samples of AV1 | Which samples have several frames, notes or a switch between streams | `av1f`, `av1m`, `av1s`, `av1M`: Chromium has none of the names, and Firefox two of them inside of other words | AV1's binding, 2.5 to 2.8 | 17 |
| The index of a file | | `fidx`, which another standard defines | MIAF 7.2.1.3 | 3 |

What only introduces, gives examples or registers names is left out, too: 503 sentences.

**What they do differently** goes to `docs/disagreements.md` with the comparison `avif`, whose generator writes these files.
