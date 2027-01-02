/- Ported from Skia and from Chromium, and under their licenses, which are in `spec-data/skia/m159/LICENSE.md` and `spec-data/chromium/159.0.8154.112/LICENSE.md`. -/
import Images.Browser.Chromium
import Images.Exif.Browser.Chromium
import Images.Png.Browser.Crate
import Images.Png.Browser.Order

/-!
# What Chromium makes of a PNG file (spec 066 FR9, FR12, FR13, FR15)

Chromium 159.0.8154.112 has Skia's `SkPngRustCodec.cpp`, `SkPngCodecBase.cpp` and `SkCodec.cpp` around the crate `png`, and Blink's `skia_image_decoder_base.cc` around these. A frame whose data are wrong fails, and with it those that begin with what it shows.
-/

namespace Images.Png.Browser.Chromium

open Images.Gen.Png
open Images.Bmp (Picture argb)
open Images.Browser
open Images.Browser.Chromium (Change raised numbersOf)

/-! ## Files -/

/-- A file up to its image data. -/
structure Opened extends Begun where
  said : Said
  /-- What becomes of its colors. -/
  change : Change

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkPngRustCodec.cpp#L43-L79
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkPngRustCodec.cpp#L136-L240
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkPngCodecBase.cpp#L71-L89
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkHdrAgtm.cpp#L636-L651
/-- What a file says of its colors: from `cICP` on over `iCCP` and `sRGB` to `gAMA` with `cHRM` ("the precedence order", PNG 3 §4.3), each passed over where it is missing or can't be used. -/
def changeOf (s : Said) : Change :=
  let code (i : Nat) : Nat := ((s.codes.map fun b => byteAt b i).getD 0)
  -- Gray of which one bit counts, beside alpha, is taken for a mask, which isn't gray (`ToColor`).
  let isGray := s.header.type = .greyscale || s.header.type = .greyscaleWithAlpha && !(s.header.bitDepth = 8 && s.significant.any (·.data = #[1, 8]))
  let ofCodes? : Option Raster.Skcms.Profile := if s.codes.isSome && code 2 = 0 && code 3 = 1 then (Raster.Skia.ColorSpace.ofCodes? (code 0) (code 1)).map (·.profile) else none
  let ofFile? := s.profile?.bind (Raster.Skcms.Profile.read? true)
  let ofNumbers? : Option Raster.Skcms.Profile := if s.isSrgb then none else do
    let gamma := 0.00001 * (← s.gamma).toFloat32
    let toXyz ← match s.points with
      | none =>
        let v := gamma * 2.2
        if 0.95 < v && v < 1.05 then none else some .srgb
      | some points => Raster.Skia.ColorSpace.ofPoints? ([2, 3, 4, 5, 6, 7, 0, 1].map fun i => 0.00001 * (points.getD i 0).toFloat32)
    return .ofSpace { g := 1 / gamma } toXyz
  -- `isCompatibleColorProfileAndType`
  let own? := (ofCodes? <|> ofFile? <|> ofNumbers?).filter fun p => p.space ≠ Raster.Icc.code "CMYK" && (isGray || p.space ≠ Raster.Icc.code "GRAY")
  -- `get_peak_luminance`
  let peak := (([s.brightest, s.brightestSeen].filterMap id).find? (0 < ·)).map fun v => v.toFloat32 / 10000
  (own?.map fun p => Change.of p s.hasAlpha (peak.getD 1000)).getD {}

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkPngRustCodec.cpp#L359-L369
/-- The way up that its `eXIf` says. Blink takes no size from it. -/
def wayOf (s : Said) : Raster.Orientation := (s.exif.map fun data => (Images.Exif.Browser.chromium data s.header.width s.header.height).way).getD {}

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkPngRustCodec.cpp#L436-L474
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkPngRustCodec.cpp#L654-L689
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/skia/skia_image_decoder_base.cc#L69-L129
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/skia/skia_image_decoder_base.cc#L522-L530
/-- A file, if it is one here. One without the palette that it needs has a size, and nothing to show (`startDecoding`). -/
def open? (data : ByteArray) : Option (Opened ⊕ Nat × Nat) := do
  let own ← begun? data
  let h := own.header
  let said := (← own.front.foldlM (init := ({ said := { header := h } } : Crate)) Crate.chunk).said
  guard (h.width ≤ 1000000 && h.height ≤ 1000000 && h.width * h.height < 2 ^ 29)
  return if h.type = .indexedColor && said.palette.isNone then .inr ((wayOf said).size h.width h.height) else .inl { own with said, change := changeOf said }

/-! ## Pictures -/

/-- The samples of a pixel of 16 bits each as numbers between 0 and 1, which skcms gets from Chromium's decoder where a file has red, green and blue. -/
def wideOf (s : Said) (lines : ByteArray) (start k : Nat) : Raster.Skcms.Pixel :=
  let count := if s.header.type = .truecolor then 3 else 4
  let at_ (i : Nat) : Nat := sampleAt 16 lines start (count * k + i)
  let of (i : Nat) : Float32 := (at_ i).toFloat32 * (1 / 65535)
  let isClear : Bool := s.clear.any fun c => c.size = 6 && (List.range 3).all fun i => at_ i = 256 * byteAt c (2 * i) + byteAt c (2 * i + 1)
  ⟨of 0, of 1, of 2, if count = 4 then of 3 else if isClear then 0 else 1⟩

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkPngRustCodec.cpp#L723-L918
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkPngRustCodec.cpp#L987-L1197
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkPngCodecBase.cpp#L106-L173
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkPngCodecBase.cpp#L317-L403
/-- The pixels of some image data with the size in the header, whether they are whole, and whether an error of `fdeflate` ends them; multiplied by alpha where the file can have any. The frames of an animation are not (`isFrame`), since `ImageDecoder` gives them as they are. `isFilled` is for `paint`. -/
def kept (own : Opened) (h : Header) (run : Run) (start : Nat) (ends : List Nat) (isFrame : Bool := false) (isFilled : Bool := true) : Bool × Bool × Array UInt32 :=
  let s := { own.said with header := h }
  let (data, given, isStopped) := inflate h run start ends
  let read := Read.of h data given
  let high (v : Nat) : UInt8 := (v / 256).toUInt8
  let colors := Colors.of s { wide := high, alpha := high } false
  -- One of 16 bits is clear where its bytes are those of `tRNS`, and that has no more then.
  let size : Nat := if h.type = .truecolor then 6 else 2
  let isLonger : Bool := s.clear.any fun c => c.size ≠ size
  let colors := { colors with other := colors.palette.back?.getD 0xff000000, clear? := if h.bitDepth = 16 && isLonger then none else colors.clear? }
  let painted := paint h (colors.pixel read.lines) 0 read.count isFilled
  let multiply (all : Array UInt32) : Array UInt32 := if s.hasAlpha then converted multiplied all else all
  -- What the decoder makes of a file whose profile Skia has no space for.
  let isWide : Bool := h.bitDepth = 16 && (h.type = .truecolor || h.type = .truecolorWithAlpha)
  let decoded (change : Raster.Skcms.Pixel → UInt32) : Array UInt32 :=
    if isWide then paint h (fun start k => change (wideOf s read.lines start k)) 0 read.count isFilled
    else converted (fun c => if c >>> 24 = 0 then 0 else change (numbersOf c)) painted
  let c := own.change
  (read.isWhole, isStopped, if isFrame then (c.straight?.map decoded).getD painted
    else if let (true, some draw) := (isWide, c.wide?) then decoded draw
    else match c.drawn?, c.multiplied? with
      | some (false, draw), _ => converted draw ((c.straight?.map decoded).getD painted)
      | some (true, draw), some change => converted draw (decoded change)
      | some (true, draw), none => converted draw (multiply painted)
      | none, some change => decoded change
      | none, none => multiply painted)


/-- The static image. -/
def Opened.still (own : Opened) : Picture :=
  let (_, _, pixels) := kept own own.header own.run own.start (endsOf own.run)
  turned (wayOf own.said) { width := own.header.width, height := own.header.height, pixels := if own.said.hasAlpha then converted raised pixels else pixels }

/-! ## Frames -/

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkPngRustCodec.cpp#L308-L343
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/opts/SkRasterPipeline_opts.h#L2550
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/opts/SkRasterPipeline_opts.h#L2802-L2818
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/opts/SkRasterPipeline_opts.h#L3273-L3296
/-- One color over another in the frames of Chromium's `ImageDecoder`, which aren't multiplied by alpha (`blendRow`): by Skia's pipeline in binary32, multiplied first and divided at the end. An element has the frames multiplied, which can be off by one. -/
def overPipeline (own below : UInt32) : UInt32 :=
  let of (c shift : UInt32) : Float32 := (c >>> shift &&& 255).toFloat32 * (1 / 255)
  let (sa, da) := (of own 24, of below 24)
  let a := Raster.Skia.Pipeline.mad da (1 - sa) sa
  let over := if a == 0 then 0 else 1 / a
  let channel (shift : UInt32) : UInt8 := Raster.Skia.Pipeline.toByte (Raster.Skia.Pipeline.mad (of below shift * da) (1 - sa) (of own shift * sa) * over)
  argb (Raster.Skia.Pipeline.toByte a) (channel 16) (channel 8) (channel 0)

-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/skia/skia_image_decoder_base.cc#L248-L509
-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkCodec.cpp#L381-L476
/-- All frames of a file with `acTL`, and what an element has of the first one, which are the rows that came. One that fails has no picture, as little as those that need it. -/
def Opened.frames (own : Opened) (crate : Crate) (count : Nat) : List (fcTL × Option Picture) × Picture :=
  let s := own.said
  let h := s.header
  let run := own.run
  -- Image data that no frame has are passed over.
  let first? : Option Found.Frame := s.first.map fun control => { control, run, start := own.start, ends := endsOf run }
  let all := moreFrames own.chunks count (count + 1) run.next { crate with isBehind := true } run.isPassed first?.toList
  let needs := requiredFrames h s.hasAlpha (all.map (·.control)).toArray
  -- Rows of a pass fill those around them only where the rows of the frame are whole ones of the canvas (`expandDecodedInterlacedRow`).
  let read (one : Found.Frame) : Bool × Bool × Array UInt32 :=
    let c := one.control
    kept own (sizedAs h c) one.run one.start one.ends true (c.x_offset = 0 || c.y_offset + c.height < h.height)
  -- The chunks of a frame have to be right, too. Behind an error of `fdeflate` no frame is read any more, since each is read behind the one before it.
  let frames := (all.zipIdx.foldl (init := ((#[] : Array (fcTL × Option Picture)), true)) fun (done, isOpen) (one, i) =>
    let c := one.control
    let ground? : Option Picture := match (needs[i]?).join with
      | none => some (emptyOf h)
      | some k => (done[k]?.bind (·.2)).map fun p => let before := (done[k]?.getD default).1; if before.dispose_op = 1 then clear p before else p
    if !isOpen || ground?.isNone then (done.push (c, none), isOpen) else
    let (isWhole, isStopped, pixels) := read one
    let own? : Option Picture := do
      let ground ← ground?
      guard (isWhole && one.run.isPassed)
      return onto ground c.x_offset c.y_offset c.width c.height pixels (if i ≠ 0 && c.blend_op = 1 && s.hasAlpha then overPipeline else fun own _ => own)
    (done.push (c, own?), !isStopped)).1.toList
  let still := (frames.head?.bind (·.2)).getD ((all.head?.map fun one => let c := one.control; onto (emptyOf h) c.x_offset c.y_offset c.width c.height (read one).2.2 fun own _ => own).getD (emptyOf h))
  (frames, still)

/-! ## A page -/

-- From https://github.com/google/skia/blob/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/codec/SkPngRustCodec.cpp#L1309-L1332
-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/skia/skia_image_decoder_base.cc#L131-L202
/-- What a page has of a file whose image data begin somewhere. -/
def Opened.film (own : Opened) : Film := match own.said.animation, own.front.foldlM (init := ({ said := { header := own.header } } : Crate)) Crate.chunk with
  | some (count, plays), some crate =>
    -- The colors are changed when a frame is drawn.
    let seen : UInt32 → UInt32 := match own.change.drawn? with
      | some (isMultiplied, draw) => fun c => raised (draw (if isMultiplied then multiplied c else c))
      | none => fun c => raised (multiplied c)
    let framed : UInt32 → UInt32 := (own.change.framed?.map fun draw c => raised (draw (multiplied c))).getD seen
    let show_ (f : UInt32 → UInt32) (p : Picture) : Picture := turned (wayOf own.said) { p with pixels := converted f p.pixels }
    let (all, still) := own.frames crate count
    { still := show_ seen still, frames := all.map fun (c, p) => { picture? := p.map (show_ framed), milliseconds := timeOf c }, plays := if count = 1 then some 1 else if plays = 0 then none else some plays }
  | _, _ => { still := own.still }

/-- What a page has of a file. -/
def film? (data : ByteArray) : Option Film := (open? data).map fun
  | .inr (width, height) => { still := { width, height, pixels := .replicate (width * height) 0 } }
  | .inl own => own.film

-- From https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/image-decoders/ico/ico_image_decoder.cc#L195-L246
/-- The picture of an icon that has the file as an entry. Exif doesn't turn it. The colors are those of sRGB in an icon, and a file with others has to be copied for it. That is done where the icon has more than one entry; the picture of the only one is to be
made right where it is drawn, and a file with other colors doesn't fit there. -/
def entry? (data : ByteArray) (isAlone : Bool) : Option Picture := (open? data).bind fun
  | .inr _ => none
  | .inl own =>
    if isAlone && own.change.copied?.isSome then none
    else some { own with said := { own.said with exif := none }, change := { own.change with drawn? := own.change.copied?.map (true, ·), framed? := none, wide? := none } }.film.still

end Images.Png.Browser.Chromium
