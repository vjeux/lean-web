import Images.Jpeg.Decode
import Raster.Layout

/-!
# What files say of their colors (ITU-T T.871, JFIF, and T.872, printing)

T.81 leaves the meaning of components to applications. JFIF, whose text is T.871, has one or three of them, with a segment that says how large a pixel is and may have a small picture. T.872 adds four
components, profiles of the ICC, and the segment of Adobe that says which transform an encoder took.
-/

namespace Images.Jpeg.Files

open Images.Gen.Jpeg Raster

/-! ## JFIF's segments (T.871 §6.3, §6.4, §10) -/

/-- What the densities of a JFIF segment are for (T.871 §10.1). -/
inductive Units where
  /-- They say only which shape a pixel has: its width to its height is as `Vdensity` to `Hdensity`. -/
  | aspect
  | perInch
  | perCentimeter
deriving Repr, DecidableEq, Inhabited

def Units.of? : Nat → Option Units
  | 0 => some .aspect
  | 1 => some .perInch
  | 2 => some .perCentimeter
  | _ => none

/-- A color with 8 bits for each channel. -/
structure Rgb where
  red : UInt8
  green : UInt8
  blue : UInt8
deriving Repr, DecidableEq, Inhabited

def Rgb.layout : Layout .own (Nat × Nat × Nat) := .pair (.number 1) <| .pair (.number 1) (.number 1)

/-- The identifiers of the two kinds of segments, each with a zero behind it (T.871 §10.1, §10.2). -/
def jfif : ByteArray := ⟨#[0x4A, 0x46, 0x49, 0x46, 0x00]⟩
def jfxx : ByteArray := ⟨#[0x4A, 0x46, 0x58, 0x58, 0x00]⟩

/-- The JFIF segment: APP0 with this identifier, which comes right behind SOI (T.871 §6.3, §10.1). -/
structure Jfif where
  /-- X'0102' for version 1.02: the first byte is for large changes. -/
  version : Nat
  units : Nat
  Hdensity : Nat
  Vdensity : Nat
  HthumbnailA : Nat
  VthumbnailA : Nat
  /-- The pixels of the small picture, row by row from the top, none when one of its numbers is 0. -/
  pixels : Array (Nat × Nat × Nat)
deriving Repr, DecidableEq, Inhabited

/-- The bytes of the segment behind its length. -/
def Jfif.layout : Layout .own Jfif :=
  .map (.pair (.exactly jfif) <| .pair (.number 2) <| .pair (.number 1) <| .pair (.number 2) <| .pair (.number 2) <| .andThen (.pair (.number 1) (.number 1)) fun (H, V) => .array (H * V) Rgb.layout)
    (fun (_, version, units, Hdensity, Vdensity, (HthumbnailA, VthumbnailA), pixels) => ⟨version, units, Hdensity, Vdensity, HthumbnailA, VthumbnailA, pixels⟩)
    fun x => ((), x.version, x.units, x.Hdensity, x.Vdensity, (x.HthumbnailA, x.VthumbnailA), x.pixels)

/-- What the segment has to say its length is, `16 + 3 · k` for `k` pixels (T.871 §10.1). -/
def Jfif.Lp (x : Jfif) : Nat := 16 + 3 * (x.HthumbnailA * x.VthumbnailA)

/-- Whether its numbers are those that a file of version 1.02 has (T.871 §10.1). -/
def Jfif.isInRange (x : Jfif) : Bool := x.version = 0x0102 && x.units ≤ 2 && 0 < x.Hdensity && 0 < x.Vdensity

/-- How wide a pixel is by its height. -/
def Jfif.pixelRatio (x : Jfif) : Rat := x.Vdensity / x.Hdensity

/-- Whether some bytes begin so. -/
def begins (data own : ByteArray) : Bool := data.extract 0 own.size == own

/-- Whether components are numbered as those of a JFIF file: 1 alone, or 1, 2 and 3 for Y, CB and CR (T.871 §6.1, §10.3). -/
def isNumbered (header : FrameHeader) : Bool := let ids := header.components.toList.map (·.C); ids = [1] || ids = [1, 2, 3]

/-- What a small picture has to be that is a JPEG image itself: one of the baseline process from its SOI marker to its EOI marker, with one component or three by JFIF's numbers, whatever the large one has,
and without JFIF's own segments (T.871 §10.3). -/
def isThumbnail (data : ByteArray) : Bool :=
  let segments := segmentsOf data
  begins data ⟨#[0xFF, 0xD8]⟩ && segments.getLast?.any (·.1 = .eoi) && !(segments.any fun (marker, own) => marker = .app 0 && (begins own jfif || begins own jfxx)) &&
    match frames data with
    | [(coding, header)] => coding.process = .baseline && header.P = 8 && isNumbered header
    | _ => false

/-- A small picture in a segment of its own (T.871 §10.2 to §10.5). -/
inductive Extension where
  /-- A JPEG image of the baseline process, without JFIF's own segments in it. -/
  | jpeg (data : ByteArray)
  /-- One byte for each pixel, and 256 colors that these are. -/
  | palette (HthumbnailB VthumbnailB : Nat) (Palette : Array (Nat × Nat × Nat)) (pixels : ByteArray)
  | rgb (HthumbnailC VthumbnailC : Nat) (pixels : Array (Nat × Nat × Nat))
  /-- A code that T.871 does not have. A decoder passes over it (T.871 §6.4). -/
  | other (extension_code : Nat) (extension_data : ByteArray)
deriving DecidableEq, Inhabited

/-- The bytes behind the identifier: a code, and what it says. None when the small picture is none that the code can have, one without a pixel too. -/
def Extension.of? (data : ByteArray) : Option Extension := do
  let (code, i) ← (Layout.number 1).readAt data 0 data.size
  let rest := data.extract i data.size
  match code with
  | 0x10 => if isThumbnail rest then return .jpeg rest else none
  | 0x11 =>
    let ((H, V), colors, pixels) ← (Layout.andThen (.pair (.number 1) (.number 1)) fun (H, V) => .pair (.array 256 Rgb.layout) (.bytes (H * V))).toEnd.of rest
    if H = 0 || V = 0 then none else return .palette H V colors pixels
  | 0x13 =>
    let ((H, V), pixels) ← (Layout.andThen (.pair (.number 1) (.number 1)) fun (H, V) => .array (H * V) Rgb.layout).toEnd.of rest
    if H = 0 || V = 0 then none else return .rgb H V pixels
  | code => return .other code rest

/-- The pixels of a small picture that is no JPEG image, as colors. -/
def Extension.colors : Extension → Array (Nat × Nat × Nat)
  | .palette _ _ colors pixels => pixels.data.map fun i => colors.getD i.toNat (0, 0, 0)
  | .rgb _ _ pixels => pixels
  | _ => #[]

/-- What segments of applications say, those of JFIF, the ICC and Adobe. -/
structure Said where
  jfif : Option Jfif := none
  extensions : Array Extension := #[]
  /-- The ICC profile, from all of its segments (T.872 §6.5.2). -/
  profile : Option ByteArray := none
  /-- The transform of Adobe's segment (T.872 §6.5.3). -/
  transform : Option Nat := none
deriving Inhabited

/-- "ICC_PROFILE" with a zero behind it (T.872 §6.5.2). -/
def iccProfile : ByteArray := ⟨#[0x49, 0x43, 0x43, 0x5F, 0x50, 0x52, 0x4F, 0x46, 0x49, 0x4C, 0x45, 0x00]⟩

/-- "Adobe" with a zero behind it (T.872 §6.5.3). -/
def adobe : ByteArray := ⟨#[0x41, 0x64, 0x6F, 0x62, 0x65, 0x00]⟩

/-- The pieces of a profile in their order. Behind the identifier stand the number of a piece, from 1, and how many there are, by the ICC's own specification, which T.872 leads to but does not repeat (§6.5.2;
`docs/open-points.md`). Where a piece has no such numbers, all of them follow each other as they are. -/
def joined (pieces : List ByteArray) : Option ByteArray :=
  -- [ICC.1:2001-04: B.4/12]
  let numbered := pieces.map fun p => (((p[0]?).getD 0).toNat, ((p[1]?).getD 0).toNat, p.extract 2 p.size)
  -- [ICC.1:2001-04: B.4/13]
  let isCounted := numbered.all fun (i, count, _) => 1 ≤ i && i ≤ count && count = pieces.length
  let ordered := if isCounted then (numbered.mergeSort fun a b => a.1 ≤ b.1).map (·.2.2) else pieces
  -- [ICC.1:2001-04: B.4/10]
  if pieces.isEmpty then none else some (ordered.foldl (· ++ ·) .empty)

/-- Whether a segment has a piece of a profile. [ICC.1:2001-04: B.4/3, 5] -/
def isOfProfile (segment : Marker × ByteArray) : Bool := segment.1 = .app 2 && begins segment.2 iccProfile

/-- What the segments of a file say that stand in front of its first scan, in their order. An APP0 segment of another application is none of JFIF's (T.871 §6.5), and so is any other segment (T.872 §6.5.4). -/
def said (segments : Array (Marker × ByteArray)) : Said :=
  let read (all : Said) : Marker × ByteArray → Said
    | (.app 0, data) =>
      if begins data jfif then { all with jfif := all.jfif <|> Jfif.layout.toEnd.of data }
      else if begins data jfxx then
        match Extension.of? (data.extract jfxx.size data.size) with
        | some extension => { all with extensions := all.extensions.push extension }
        | none => all
      else all
    | (.app 14, data) => if begins data adobe then { all with transform := all.transform <|> (data[11]?).map (·.toNat) } else all
    | _ => all
  let pieces := (segments.toList.filter isOfProfile).map fun (_, data) => data.extract iccProfile.size data.size
  { segments.foldl read {} with profile := joined pieces }


/-! ## Which colors components are (T.871 §6.2, T.872 §6.1, §6.3, §6.5.3) -/

/-- What the components of an image are, in their order. -/
inductive Colors where
  /-- From black, 0, to white. -/
  | gray
  /-- Luminance and two of chrominance, which are 0 at 128 (T.871 §7). -/
  | ycc
  | rgb
  /-- 0 is no ink. -/
  | cmyk
  /-- The same as 255 less the ink, as Adobe's files have it. -/
  | complementedCmyk
  /-- The three inks as luminance and chrominance, and 255 less the black (T.872 §7). -/
  | ycck
deriving Repr, DecidableEq, Inhabited

/-- The colors by the number of components and the transform that Adobe's segment has, if there is one. Another number of components, or another transform, has none. -/
def colors? (count : Nat) (transform : Option Nat) : Option Colors := match count, transform with
  | 1, _ => some .gray
  | 3, none | 3, some 1 => some .ycc
  | 3, some 0 => some .rgb
  | 4, none => some .cmyk
  | 4, some 0 => some .complementedCmyk
  | 4, some 2 => some .ycck
  | _, _ => none

/-! ## Conversions (T.871 §7, T.872 §7) -/

/-- The nearest integer, half of the way up (T.871 §7). -/
def round (x : Rat) : Int := (x + 1 / 2).floor

/-- A number as one of 8 bits (T.871 §7). -/
def clamp (x : Int) : Int := min (max 0 x) 255

/-- Of the signals of ITU-R BT.601, E′Y from 0 to 1 and the other two from -1/2 to 1/2, the numbers of JFIF: all 256 values are in use (T.871 §6.2, §7). -/
def ofSignals (EY ECB ECR : Rat) : Int × Int × Int := (clamp (round (255 * EY)), clamp (round (255 * ECB + 128)), clamp (round (255 * ECR + 128)))

/-- From colors with 0 for black and 255 for white (T.871 §7). -/
def ofRgb (R G B : Rat) : Int × Int × Int :=
  (clamp (round (0.299 * R + 0.587 * G + 0.114 * B)), clamp (round ((-0.299 * R - 0.587 * G + 0.886 * B) / 1.772 + 128)),
   clamp (round ((0.701 * R - 0.587 * G - 0.114 * B) / 1.402 + 128)))

/-- And back (T.871 §7). -/
def toRgb (Y CB CR : Rat) : Int × Int × Int :=
  (clamp (round (Y + 1.402 * (CR - 128))), clamp (round (Y - (0.114 * 1.772 * (CB - 128) + 0.299 * 1.402 * (CR - 128)) / 0.587)), clamp (round (Y + 1.772 * (CB - 128))))

/-- The same with factors of four decimals, which the text allows for (T.871 §7). -/
def ofRgbShort (R G B : Rat) : Int × Int × Int :=
  (clamp (round (0.299 * R + 0.587 * G + 0.114 * B)), clamp (round (-0.1687 * R - 0.3313 * G + 0.5 * B + 128)), clamp (round (0.5 * R - 0.4187 * G - 0.0813 * B + 128)))

def toRgbShort (Y CB CR : Rat) : Int × Int × Int :=
  (clamp (round (Y + 1.402 * (CR - 128))), clamp (round (Y - 0.3441 * (CB - 128) - 0.7141 * (CR - 128))), clamp (round (Y + 1.772 * (CB - 128))))

/-- 255 less a number (T.872 §3.2). -/
def complement (x : Int) : Int := 255 - x

/-- Inks as YCCK: cyan, magenta and yellow are converted as red, green and blue would be, and the black is its complement (T.872 §7). -/
def ofCmyk (C M Y K : Int) : Int × Int × Int × Int := let (Y, CB, CR) := ofRgb C M Y; (Y, CB, CR, complement K)

/-- And back. -/
def toCmyk (Y CB CR K : Int) : Int × Int × Int × Int := let (C, M, Y) := toRgb Y CB CR; (C, M, Y, complement K)

/-! ## Where samples are (T.871 §8, §9) -/

/-- Where the first sample of a smaller component is in the largest one, from the middle of its first sample: `(largest / own) / 2 - 1/2`, for the columns and for the lines alike (T.871 §9). The first line of a
picture is its top, and the first column its left side (T.871 §8). -/
def offset (largest own : Nat) : Rat := ((largest : Rat) / own) / 2 - 1 / 2

/-- Where the sample with a number is there. -/
def placeIn (largest own index : Nat) : Rat := offset largest own + index * ((largest : Rat) / own)

/-! ## Files that conform (T.871 §5, §6, §10, T.872 §5, §6.4) -/

/-- Whether a file has what JFIF asks of its segments: the JFIF segment comes right behind the SOI marker, its extensions right behind it, every other APP0 segment begins with the name of its application and a
zero, and a frame has one component or three, numbered 1, 2 and 3, and 8 bits for each sample (T.871 §6.1, §6.3 to §6.5, §10.1). Whether the rest is a file of T.81 is what `decode` says. -/
def isJfif (data : ByteArray) : Bool :=
  let isOwn (s : Marker × ByteArray) : Bool := s.1 = .app 0 && begins s.2 jfif
  let isExtension (s : Marker × ByteArray) : Bool := s.1 = .app 0 && begins s.2 jfxx
  let isNamed (s : Marker × ByteArray) : Bool := s.1 ≠ .app 0 || (s.2.data.findIdx? (· = 0)).any (0 < ·)
  match begins data ⟨#[0xFF, 0xD8]⟩, segmentsOf data, frames data with
  | true, _ :: first :: rest, frame :: others =>
    isOwn first && (Jfif.layout.toEnd.of first.2).any (·.isInRange) && (rest.dropWhile isExtension).all (fun s => isNamed s && !isExtension s && !isOwn s) &&
      (frame :: others).all fun (_, header) => header.P = 8 && isNumbered header
  | _, _, _ => false

/-- Whether a file has what is asked of one for printing: its frame is one of the Huffman coder that is baseline, sequential or progressive, with 8 bits, a number of lines and no DNL segment, and one, three or
four components (T.872 §6.4), and a profile stands in front of the first scan (T.872 §6.5.2). -/
def isForPrinting (data : ByteArray) : Bool :=
  let segments := segmentsOf data
  let isOfFrame (frame : Coding × FrameHeader) : Bool :=
    let (coding, header) := frame
    !coding.isArithmetic && !coding.isDifferential && coding.process ≠ .lossless && header.P = 8 && 0 < header.Y && [1, 3, 4].contains header.components.size
  !(frames data).isEmpty && (frames data).all isOfFrame && !segments.any (·.1 = .dnl) && !(segments.dropWhile (·.1 ≠ .sos)).any isOfProfile

end Images.Jpeg.Files

namespace Images.Jpeg

/-- What a decoded file says: only what stands in front of its first scan (T.871 §6.3, §6.4, T.872 §6.5.2). -/
def Decoded.said (d : Decoded) : Files.Said := Files.said (d.segments.extract 0 d.ahead)

end Images.Jpeg
