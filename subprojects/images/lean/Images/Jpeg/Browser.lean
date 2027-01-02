/- Ported from Chromium, Firefox, WebKit, Skia and libjpeg-turbo, and under their licenses, which are in `spec-data/chromium/159.0.8154.112/LICENSE.md`, `spec-data/firefox/162.0.2/LICENSE.md`, `spec-data/webkit/2413/LICENSE.md`, `spec-data/skia/m159/LICENSE.md` and `spec-data/libjpeg-turbo/3.2.2/LICENSE.md`. -/
import Images.Browser.Chromium
import Images.Browser.Firefox
import Images.Browser.Webkit
import Images.Exif.Browser.Chromium
import Images.Exif.Browser.Firefox
import Images.Exif.Browser.Webkit
import Images.Jpeg.Libjpeg.Page

/-!
# What browsers make of JPEG files (spec 066 FR3, FR9, FR15)

All three have libjpeg-turbo, which `Images.Jpeg.Libjpeg` is. What is around it is here, by their sources:

* Chromium 159.0.8154.112: `jpeg_image_decoder.cc` with version 3.1.0, `SkJpegMetadataDecoderImpl.cpp` of Skia for the segments;
* Firefox 162.0.2: `nsJPEGDecoder.cpp` with version 3.1.4.1;
* WebKit at 89ba57fa: `JPEGImageDecoder.cpp` with the system's version, 2.1.5 here.

None of them puts a marker at the end of data that are cut: they wait, and show the lines that came. A file with several scans is shown as it becomes better, so that one that is cut has all lines of the scans that were whole. Chromium and Firefox
begin with that when every component has something, and WebKit at once. Lines that never came are clear in Chromium and WebKit, and white in Firefox.

The versions of Chromium and Firefox have no arithmetic coding, and the one of WebKit has no lossless frames and no samples of 12 bits. What only the first two have, they read and can't show: pages have 8 bits, and no colors of a lossless file are
converted, gray ones neither.
-/

namespace Images.Jpeg.Browser

open Images.Bmp (Picture argb)
open Images.Jpeg.Libjpeg
open Images.Browser (Profile Film converted turned fits blank)

/-! ## Reading -/

/-- How far a file was read. -/
structure Ended where
  reader : Reader
  /-- Whether the first scan says that there are more. -/
  isMany : Bool
  /-- None when the end of the image was there. -/
  why? : Option Refusal
  /-- The number of the scan with which every component has something. -/
  first? : Option Nat := none
deriving Inhabited

/-- The scans behind the header of the first one. -/
def scansOf : Nat → Ended → Ended
  | 0, e => e
  | more + 1, e => match (scan Reader.advance).run e.reader with
    | .error why r => { e with reader := r, why? := some why }
    | .ok _ r =>
      let e := { e with first? := e.first?.orElse fun _ => if isSeen r then some r.scans else none }
      match toScan.run r with
      | .error why r => { e with reader := r, why? := some why }
      -- Nobody looks for damage any more then.
      | .ok false r => { e with reader := if r.page.isSome then r.advance else r, why? := if r.lacks then some .missing else none }
      | .ok true r =>
        if !e.isMany then { e with reader := r, why? := some (.marker 0xDA) }
        else scansOf more { e with reader := { r with wasDamaged := r.isDamaged }, why? := some .noScan }

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsJPEGDecoder.cpp#L208-L211
/-- A file up to its first scan: what the header says. -/
def headerOf? (manner : Manner) (data : ByteArray) : Option Reader :=
  let read : R Bool := do
    let hasScan ← toScan
    if hasScan then checkFrame
    return hasScan
  match read.run { data, manner } with
  | .ok true r => some r
  | _ => none

/-! ## Lines -/

/-- How many rows of units can be shown of the scan that is read. Where coefficients are guessed, the DC coefficients have to be two rows ahead. -/
def rowsIn (r : Reader) : Nat := r.finished - if isGuessed r && r.Ss = 0 then 2 else 0

-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/jpeg/jpeg_image_decoder.cc#L588-L677
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsJPEGDecoder.cpp#L517-L631
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/jpeg/JPEGImageDecoder.cpp#L438-L488
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/jpeg/jpeg_image_decoder.cc#L195-L204
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsJPEGDecoder.cpp#L776-L785
/-- How many lines a browser shows by the time when nothing more comes. It has read all that there is before it shows the first one, so that the same coefficients give all of them. None where nothing is shown. -/
def Ended.lines? (e : Ended) (profile : Profile) : Option Nat :=
  let r := e.reader
  let n := r.scans
  if !e.isMany then some (if e.why?.isNone then r.height else linesIn r r.finished)
  else
    -- Of a sequential file nobody knows before its end that each component has something.
    let first? := if profile = .webkit then some 1 else e.first?.orElse fun _ => if isSeen r || !r.isProgressive && e.why?.isNone then some n else none
    let limit := match profile with | .chromium => 100 | .firefox => 1000 | .webkit => 2 ^ 32
    if limit ≤ n then none
    else match first?, e.why? with
      | some _, none => some r.height
      | some first, some .cut => some (if first < n then r.height else linesIn r (rowsIn r))
      | _, _ => none

-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/jpeg/jpeg_image_decoder.cc#L611-L613
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/jpeg/jpeg_image_decoder.cc#L628-L650
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/jpeg/jpeg_image_decoder.cc#L784-L801
/-- What a browser shows of a file whose reader is `r` in front of its first scan, and how many lines of it. Chromium shows one with many scans as they come once it has found damage in it. -/
def Ended.shown? (e : Ended) (profile : Profile) (r : Reader) (fuel : Nat) : Option (Shown × Nat) :=
  if profile = .chromium && e.isMany && e.reader.wasDamaged then
    let own := (scansOf fuel { reader := { r with page := some (r.newPage (min e.reader.scans 100 - 2)) }, isMany := true, why? := none }).reader.onPage
    some (own, own.runs.size)
  else (e.lines? profile).map fun lines => (e.reader.shown, lines)

/-! ## Exif -/

/-- The name in front of Exif's segment as far as Chromium and WebKit look at it: they take any byte behind that. -/
def exifName : ByteArray := "Exif".toUTF8.push 0

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkJpegMetadataDecoderImpl.cpp#L253-L267
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkJpegMetadataDecoderImpl.cpp#L292-L414
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsJPEGDecoder.cpp#L685-L703
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/EXIF.cpp#L96-L120
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/jpeg/JPEGImageDecoder.cpp#L128-L156
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/jpeg/JPEGImageDecoder.cpp#L158-L199
/-- What the segments in front of the image data say of a picture with this width and height. Chromium takes the first one that is Exif's, Firefox looks only at the first one of its kind, whatever that is, and WebKit takes the first of
Exif's that has an entry for the way up. -/
def exif (profile : Profile) (segments : List (Nat × ByteArray)) (width height : Nat) : Images.Exif.Said :=
  let all := segments.filterMap fun (n, data) => if n = 1 then some data else none
  let structures := (all.filter fun data => 6 < data.size && data.extract 0 5 = exifName).map fun data => data.extract 6 data.size
  match profile with
  | .chromium => (structures.head?.map fun data => Images.Exif.Browser.chromium data width height).getD {}
  | .firefox => (all.head?.bind fun data => if data.extract 0 6 = exifName.push 0 then Images.Exif.Browser.firefox? data 6 width height else none).getD {}
  | .webkit => { way := (structures.findSome? Images.Exif.Browser.webkit?).getD {} }

/-! ## Colors -/

/-- The name in front of a part of an ICC profile. -/
def iccName : ByteArray := "ICC_PROFILE".toUTF8.push 0

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkJpegMetadataDecoderImpl.cpp#L292-L414
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdicc.c#L69-L167
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/jpeg/JPEGImageDecoder.cpp#L202-L220
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/jpeg/JPEGImageDecoder.cpp#L222-L251
/-- The ICC profile in the segments of a file. In Chromium and Firefox each part has to be there once. WebKit puts them together as they stand. -/
def icc? (profile : Profile) (segments : List (Nat × ByteArray)) : Option ByteArray :=
  let least := if profile = .chromium then 15 else 14
  let parts := segments.filterMap fun (n, data) => if n = 2 && least ≤ data.size && data.extract 0 12 = iccName then some (data[12]!.toNat, data[13]!.toNat, data.extract 14 data.size) else none
  let whole (parts : List ByteArray) : Option ByteArray := let own := parts.foldl (· ++ ·) .empty; if own.isEmpty then none else some own
  match parts with
  | [] => none
  | (_, count, _) :: _ =>
    if profile = .webkit then if parts.all fun (i, count, _) => 0 < i && i ≤ count then whole (parts.map (·.2.2)) else none
    else
      -- Skia looks at no more of them than it needs.
      let parts := if profile = .chromium then parts.take count else parts
      if count = 0 || parts.length ≠ count || parts.any fun (i, own, _) => own ≠ count || i = 0 || count < i then none
      else ((List.range count).mapM fun i => (parts.find? (·.1 = i + 1)).map (·.2.2)).bind whole

/-- What a browser does with the opaque colors of a file by its profile, where the components are `colors`: made once, for all of its pixels. -/
inductive Change where
  | none
  | blink (own : Images.Browser.Chromium.Opaque)
  | other (change : UInt32 → UInt32)

/-- The same for one color. -/
def Change.apply : Change → UInt32 → UInt32
  | .none, v => v
  | .blink own, v => own.apply v
  | .other f, v => f v

-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/jpeg/jpeg_image_decoder.cc#L481-L504
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsJPEGDecoder.cpp#L319-L358
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/jpeg/JPEGImageDecoder.cpp#L735-L747
def changeOf (profile : Profile) (colors : Colors) (data : ByteArray) : Change :=
  let space := Raster.bigEndian data 16 4
  let isInk := colors = .cmyk || colors = .ycck
  match profile with
  | .chromium => match Raster.Skcms.Profile.read? true data with
    | none => .none
    | some own =>
      let is (name : String) : Bool := own.space = Raster.Icc.code name
      if if isInk then is "CMYK" else is "RGB " || colors = .gray && is "GRAY" then .blink (Images.Browser.Chromium.Change.of own false 1000).toOpaque else .none
  | .firefox => if space = Raster.Icc.code "RGB " || space = Raster.Icc.code "GRAY" && colors = .gray then (((Raster.Qcms.Profile.read? data).bind Images.Browser.Firefox.Change.of?).map (.other ·.change)).getD .none else .none
  | .webkit => if !isInk && space = Raster.Icc.code "RGB " then ((Images.Browser.Webkit.change? data).map .other).getD .none else .none

-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/jpeg/jpeg_image_decoder.cc#L1130-L1149
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/gfx/2d/Swizzle.cpp#L1189-L1253
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/jpeg/JPEGImageDecoder.cpp#L592-L617
/-- A line of pixels as colors. Inks are what they let through, each times that of black, as Adobe's files have them. -/
def colorsOf (s : Shown) (line : ByteArray) (out : Array UInt32) : Array UInt32 :=
  let of (i : Nat) : UInt8 := line[i]?.getD 0
  match s.colors with
  | .gray => Nat.fold s.width (init := out) fun x _ out => out.push (argb 255 (of x) (of x) (of x))
  | .rgb | .ycc => Nat.fold s.width (init := out) fun x _ out => out.push (argb 255 (of (3 * x)) (of (3 * x + 1)) (of (3 * x + 2)))
  | _ => Nat.fold s.width (init := out) fun x _ out =>
    let ink (i : Nat) : UInt8 := ((of (4 * x + i)).toNat * (of (4 * x + 3)).toNat / 255).toUInt8
    out.push (argb 255 (ink 0) (ink 1) (ink 2))

/-- The first lines of what is shown, with a browser's colors. -/
def paint (change : UInt32 → UInt32) (s : Shown) (count : Nat) (out : Array UInt32) : Array UInt32 :=
  (s.runs.foldl (init := (out, 0)) fun (out, y) (many, line) =>
    let n := min (y + many) count - y
    if n = 0 then (out, y + many) else
      let own := converted change (colorsOf s line (.emptyWithCapacity s.width))
      (Nat.fold n (init := out) fun _ _ out => out ++ own, y + many)).1

/-! ## Pages -/

-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/image_decoder.cc#L130-L133
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/jpeg/jpeg_image_decoder.cc#L377-L689
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/image/decoders/nsJPEGDecoder.cpp#L185-L676
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/ScalableImageDecoder.cpp#L76-L79
-- From https://github.com/WebKit/WebKit/blob/89ba57fa07876230a8da067603e79e30281af544/Source/WebCore/platform/image-decoders/jpeg/JPEGImageDecoder.cpp#L330-L502
/-- What a page has of a file: the picture that an element gives a canvas. None for a file that isn't shown. -/
def film? (profile : Profile) (data : ByteArray) : Option Film := do
  -- Two of them look at the first three bytes before they take it for a JPEG file.
  guard (profile = .firefox || data.extract 0 3 = ⟨#[0xFF, 0xD8, 0xFF]⟩)
  let manner : Manner := { waits := true, passesOver := profile = .firefox, isOld := profile = .webkit, hasArithmetic := profile = .webkit }
  let r ← headerOf? manner data
  let colors := r.colorsNow
  let ground : UInt32 := if profile = .firefox then 0xffffffff else 0
  if profile = .webkit then guard (!r.isLossless && r.precision = 8)
  let segments : List (Nat × ByteArray) := r.saved.toList.map fun (n, start, stop) => (n, data.extract start stop)
  let { way, size? } := exif profile segments r.width r.height
  -- Firefox knows how large a file is before it finds that it can't show it.
  if colors = .unknown || !fits r.width r.height then
    guard (profile = .firefox)
    let (width, height) := way.size r.width r.height
    return { still := blank width height, size? }
  let show_ (pixels : Array UInt32) (color : UInt32) : Film :=
    let all := pixels ++ Array.replicate (r.width * r.height - pixels.size) color
    { still := turned way { width := r.width, height := r.height, pixels := all }, size? }
  let icc? := icc? profile segments
  -- Gray samples need no conversion in Firefox when qcms takes them.
  let isGrayByQcms := profile = .firefox && colors = .gray && ((icc?.bind Raster.Qcms.Profile.read?).any fun own => own.gray?.isSome)
  if profile ≠ .webkit && (r.isArithmetic || r.isLossless && colors ≠ .rgb && colors ≠ .cmyk && !isGrayByQcms) then return show_ #[] 0
  let .ok _ r := beginFrame.run { r with isDamaged := false } | return show_ #[] 0
  let fuel := data.size + 4
  let e := scansOf fuel { reader := r, isMany := r.hasManyScans r.members.size, why? := none }
  -- An error takes the whole picture with it in Firefox, but for a frame that nobody can decode behind the last line.
  let isLost := profile = .firefox && match e.why? with
    | none | some .cut => false
    | some (.marker m) => e.isMany || ![0xC5, 0xC6, 0xC7, 0xC8, 0xCD, 0xCE, 0xCF].contains m
    | some _ => true
  if isLost then return show_ #[] 0
  match e.shown? profile r fuel with
  | none => return show_ #[] (if profile = .firefox && 1000 ≤ e.reader.scans then 0 else ground)
  | some (own, lines) =>
    -- That samples have more bits is an error when the first line is asked for.
    if 8 < r.precision then return show_ #[] 0
    let change := (icc?.map (changeOf profile colors)).getD .none
    return show_ (paint change.apply own lines (.emptyWithCapacity (r.width * r.height))) ground

end Images.Jpeg.Browser
