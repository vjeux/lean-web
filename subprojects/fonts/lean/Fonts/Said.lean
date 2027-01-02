import Fonts.Layout.Described
import Fonts.Metrics
import Fonts.Names
import Fonts.Style
import Fonts.Table.Bitmap
import Fonts.TrueType.Glyph

/-!
# What a whole font says of itself, by its tables

The functions of `Fonts.Style` and `Fonts.Bitmap` are about numbers; here they are asked of a font: the name of its style at a place on its axes, the languages that it is made for, the box of its ideographs, its tallest and deepest glyphs at a size, what it
wants done at a size, the pictures of its glyphs, and what a signature of it is about.
-/

namespace Fonts

open Rules

/-! ## Names -/

/-- The name of a style at a place on the axes (`stat#`): the numbers of the names that make it, those of them that go to the family and to the style in a model of weights, widths and slants, and the same in one that has four styles for each family. -/
structure StyleName where
  names : List Nat
  family : List Nat
  style : List Nat
  familyOfFour : List Nat
  styleOfFour : List Nat
  /-- The place of the style that this one is linked to, such as the bold one, by axis. -/
  linked : List (Tag × Int)
deriving Repr, DecidableEq, Inhabited

/-- `user` has the value of some axes, in 1/65536, which counts as far as the axis of a font goes that varies (`otvaroverview#coordinate-scales-and-normalization`); any other axis has the default of `fvar`, or the value that the only label
for it has in a font that doesn't vary.
[`stat#alternate-font-family-models/3,19-22,26,27,29,30`, `stat#axis-value-table-format-2/5,6`] -/
def Font.styleName? (f : Font) (user : List (Tag × Int)) : Read (Option StyleName) := do
  let some h ← stat? f | return none
  let axes ← axes h
  let all ← labels h
  let own := ((← f.variationSpace?).map (·.axes.toList)).getD []
  let value? (tag : Tag) : Option Int := match own.find? (·.axisTag = tag) with
    | some a => some (((user.lookup tag).map fun value => max a.minValue (min a.maxValue value)).getD a.defaultValue)
    | none => user.lookup tag
  let values := axes.zipIdx.filterMap fun (a, k) =>
    let only? := match all.filter fun x => x.format ≠ 4 && x.flags % 2 = 0 && x.values.any (·.1 = k) with
      | [x] => x.values.head?.map (·.2)
      | _ => none
    (value? a.axisTag <|> only?).map (k, ·)
  let own := Stat.labelsOf axes all values
  let (family, style) := Stat.projected h axes own false
  let (familyOfFour, styleOfFour) := Stat.projected h axes own true
  let tables ← match ← h.offsetToAxisValueOffsets.get? with
    | some t => (← list t.axisValueOffsets).filterMapM fun l => return l.get.toOption
    | none => pure []
  let linked := values.filterMap fun (k, value) => do return ((← axes[k]?).axisTag, ← Stat.linked? tables k value)
  return some { names := Stat.nameOf h axes own, family, style, familyOfFour, styleOfFour, linked }

/-- A text of the table `name`, with its platform and its language: a number of that platform, and the tag that a table of version 1 has for one from 0x8000 on (`name#naming-table-version-1/10`). -/
structure NameText where
  platform : Nat
  language : Nat
  tag? : Option String := none
  text : String
deriving Repr, DecidableEq, Inhabited

namespace Name

/-- The characters of numbers of 16 bits, or nothing where one half of a pair stands alone. -/
def charactersOf? : List Nat → Option (List Char)
  | [] => some []
  | [a] => if 0xD800 ≤ a && a < 0xE000 then none else some [Char.ofNat a]
  | a :: b :: rest =>
    if 0xD800 ≤ a && a < 0xDC00 then
      if 0xDC00 ≤ b && b < 0xE000 then (Char.ofNat (0x10000 + (a - 0xD800) * 0x400 + (b - 0xDC00)) :: ·) <$> charactersOf? rest else none
    else if 0xDC00 ≤ a && a < 0xE000 then none
    else (Char.ofNat a :: ·) <$> charactersOf? (b :: rest)

/-- Whether the texts of a platform and an encoding are in UTF-16: all of the Unicode platform (`name#unicode-platform-platform-id--0/10`), and all of Windows but for three encodings with code pages (`name#windows-encoding-ids/5,6`).
[`name/Unicode platform (platform ID = 0)/1,2`] -/
def isUtf16 (platform encoding : Nat) : Bool :=
  platform = Platform.unicode || (platform = Platform.windows && ![WindowsEncoding.PRC, WindowsEncoding.Big5, WindowsEncoding.wansung].contains encoding)

end Name

/-- The texts that a font has for one of its names, in the order of its records: those in UTF-16. The others, which are in the code pages of East Asia or of the Macintosh, are left out (`docs/open-points.md`).
[`name#/6`, `name#naming-table-header/2-4`, `name#naming-table-version-1/2-5,12,13,16,17`, `name#unicode-platform-platform-id--0/9`, `name/Naming table version 0/5`,
`name/Naming table version 1/7`] -/
def Font.texts (f : Font) (name : Nat) : Read (List NameText) := do
  let some (_, t) ← f.known? (.of "name") Name.NamingTable.read | return []
  let textOf (units? : Option (List Nat)) : Option String := (units?.bind Name.charactersOf?).map String.ofList
  let tags ← match t.langTagRecord with
    | some all => (← list all).mapM fun l => return textOf (← Rules.units? l.langTagOffset l.length)
    | none => pure []
  (← list t.nameRecord).filterMapM fun r => do
    if r.nameID ≠ name || !Name.isUtf16 r.platformID r.encodingID then return none
    return (textOf (← Rules.units? r.stringOffset r.length)).map fun text => { platform := r.platformID, language := r.languageID, tag? := if r.languageID ≥ 0x8000 then (tags[r.languageID - 0x8000]?).join else none, text }

/-- What the table `meta` has under its two tags for languages (`meta#table-formats`): the first record with a tag counts, and its data are text in UTF-8. What others have need be no text, and isn't read.
[`meta#metadata-tags/10,15,17,19,21`, `meta#table-formats/5-8`] -/
def Font.metadata (f : Font) : Read (List (Tag × String)) := do
  let some (_, h) ← f.known? (.of "meta") Meta.MetaHeader.read | return []
  (← list h.dataMaps).filterMapM fun m => do
    if ![Tag.of "dlng", .of "slng"].contains m.tag then return none
    let own ← (← m.dataOffset.bytes).sub 0 m.dataLength
    return (String.fromUTF8? (← (List.range own.size).mapM fun k => return UInt8.ofNat (← own.u8 k)).toByteArray).map (m.tag, ·)

/-- The languages that a font is made for, and those that it can write.
[`meta#dlng-and-slng-design-and-supported-languages/5,7`, `meta#metadata-tags/16,20`] -/
def Font.languages (f : Font) : Read (Option (List Meta.ScriptLangTag) × Option (List Meta.ScriptLangTag)) := do
  let own ← f.metadata
  return (Meta.languages own "dlng", Meta.languages own "slng")

/-! ## Ideographs -/

/-- The scripts whose baselines are those of ideographs, in the order in which they are asked for (`ttoreg#`). -/
def cjkScripts : List Tag := ["hani", "kana", "hang", "bopo"].map Tag.of

/-- What a font says of its ideographs: the box around each, the middle of it, the box of their ink, and whether its vertical axis has a left edge that cannot be right. -/
structure Ideographs where
  em : Base.EmBox
  center : Int × Int
  face? : Option Base.EmBox
  hasWrongEdge : Bool
deriving Repr, DecidableEq, Inhabited

/-- The same at an instance, whose baselines and typographic ascender and descender can vary (`base#itemvariationstore-table`, `mvar#value-tags`). -/
def Font.ideographs? (f : Font) (instance_ : Coordinates := #[]) : Read (Option Ideographs) := do
  let places (isVertical : Bool) : Read (List (Tag × Rat)) := return (← f.linesOf instance_ isVertical cjkScripts [] []).baselines.places
  let (horizontal, vertical) := (← places false, ← places true)
  let os2? ← f.os2?
  let v? ← f.mvar?
  let typo? ← (os2?.bind (·.typo?)).mapM fun t => return (← Metrics.valueAt v? instance_ "hasc" t.sTypoAscender, ← Metrics.valueAt v? instance_ "hdsc" t.sTypoDescender)
  let bitOf (fields : List Nat) (k : Nat) : Bool := (fields[k / 32]?.getD 0).testBit (k % 32)
  let ranges := bitOf ((os2?.map fun t => [t.base.ulUnicodeRange1, t.base.ulUnicodeRange2, t.base.ulUnicodeRange3, t.base.ulUnicodeRange4]).getD [])
  let codePages := bitOf (((os2?.bind (·.codePages?)).map fun t => [t.ulCodePageRange1, t.ulCodePageRange2]).getD [])
  let isCjk := Base.isEastAsian (← f.languages).1 ranges codePages
  let some em := Base.ideographicEmBox? horizontal vertical (← f.head).unitsPerEm typo? isCjk | return none
  return some { em, center := em.center, face? := Base.characterFace? em horizontal vertical, hasWrongEdge := (horizontal.any (·.1 = .of "ideo")) && Base.hasWrongEdge vertical }

/-! ## Sizes -/

/-- How high and how deep all glyphs reach at a size on a device with this ratio of its resolutions, by `VDMX` (`vdmx#`). The first group for that ratio counts, be it made of all glyphs or of those for Windows' character set alone, which
its `bCharSet` says.
[`vdmx#/19`, `vdmx/Character Set Values, Version 0/1,3`, `vdmx/Character Set Values, Version 1/1`] -/
def Font.heightsAt? (f : Font) (deviceX deviceY yPelHeight : Nat) : Read (Option (Int × Int)) := do
  let some (_, h) ← f.known? (.of "VDMX") Hints.VdmxHeader.read | return none
  let some k := Hints.groupFor? ((← list h.ratRange).map fun r => (r.xRatio, r.yStartRatio, r.yEndRatio)) deviceX deviceY | return none
  let some l := (← list h.vdmxGroupOffsets)[k]? | return none
  let group ← l.get
  return Hints.heightsAt? ((← list group.entry).map fun e => (e.yPelHeight, e.yMax, e.yMin)) yPelHeight

/-- What a font wants done at a size (`gasp#gasp-table-formats`): whether its instructions are run and whether it is smoothed, each for a plain rasterizer and for one that smooths along the line too, which version 1 of the table has alone.
Without the table nothing is said, and a rasterizer has rules of its own. -/

structure Wanted where
  isFitted : Bool
  isSmoothed : Bool
  isFittedForClearType : Bool
  isSmoothedForClearType : Bool
deriving Repr, DecidableEq, Inhabited

/-- At an instance the ends of the ranges can be others, by the tags `gsp0` to `gsp9` (`gasp#gasp-table-and-opentype-font-variations`).
[`gasp#/6,7`, `gasp#gasp-table-and-opentype-font-variations/2,3`, `gasp#gasp-table-formats/5-7`, `gasp/RangeGaspBehavior flags/1,2`, `mvar#value-tags/16,17`] -/
def Font.wantedAt? (f : Font) (ppem : Nat) (instance_ : Coordinates := #[]) : Read (Option Wanted) := do
  let some (_, h) ← f.known? (.of "gasp") Hints.GaspHeader.read | return none
  let v? ← f.mvar?
  let ranges ← (← list h.gaspRanges).zipIdx.mapM fun (r, k) => do
    let last : Rat ← if k < 10 then Metrics.valueAt v? instance_ s!"gsp{k}" r.rangeMaxPPEM else pure r.rangeMaxPPEM
    return (last, r.rangeGaspBehavior)
  let some flags := Hints.behaviorAt? ranges ppem | return none
  return some { isFitted := flags.testBit 0, isSmoothed := flags.testBit 1, isFittedForClearType := h.version ≥ 1 && flags.testBit 2, isSmoothedForClearType := h.version ≥ 1 && flags.testBit 3 }

/-! ## Pictures -/

/-- A picture of a glyph: in which form it is, its bytes, the size in pixels for an em that it was made for, where its lower left corner is from the origin of the glyph, and whether the outline is drawn over it. -/
structure Picture where
  form : Tag
  data : Bytes
  ppem : Nat
  place : Rat × Rat
  hasOutline : Bool
deriving Inhabited

/-- The picture of a glyph in `sbix` for a size and a density of the pixels (`sbix#`). One whose form is `dupe` has that of another glyph of the same strike, and stays where that puts it; of the glyph itself is only the box that it is placed
from, when it has an outline. Nothing else of the strike is looked at.
[`sbix#glyph-data/8,9`, `sbix#strikes/3-8,10`, `sbix#table-dependencies/1`] -/
def Font.pictureOf? (f : Font) (glyph ppem ppi : Nat) (instance_ : Coordinates := #[]) : Read (Option Picture) := do
  let some b ← f.table? (.of "sbix") | return none
  let count ← f.numGlyphs
  let h ← Sbix.Header.read count b
  let strikes ← list h.strikeOffsets
  -- the data of a glyph in a strike: none where its two offsets are the same
  let data? (l : Link Sbix.Strike) (glyph : Nat) : Read (Option Bytes) := do
    let t ← l.get
    if glyph ≥ count then return none
    let (first, next) := (← t.glyphDataOffsets.get glyph, ← t.glyphDataOffsets.get (glyph + 1))
    if next = first then return none
    if next < first then throw "the offsets of pictures are not in order"
    return some (← (← l.toPlace.bytes).sub first (next - first))
  let sizes ← strikes.mapM fun l => do let t ← l.get; return (t.ppem, t.ppi, (← data? l glyph).isSome)
  let some k := Sbix.strikeFor? sizes ppem ppi | return none
  let some l := strikes[k]? | return none
  let next (g : Nat) : Read (Option Nat) := do
    let some own ← data? l g | return none
    if (← Sbix.GlyphData.read own).graphicType ≠ .of "dupe" then return none
    return some (← (← own.drop 8).u16 0)
  let some whose ← Sbix.resolve next (count + 1) glyph | return none
  let some own ← data? l whose | return none
  let d ← Sbix.GlyphData.read own
  -- the lower left corner of the outline, at the instance
  let corner? ← do
    let outline ← f.outline instance_ glyph
    match outline.points.toList.map fun p => (p.x, p.y) with
    | [] => pure none
    | (x, y) :: rest => pure (some (rest.foldl (fun (a, b) (x, y) => (min a x, min b y)) (x, y)))
  return some { form := d.graphicType, data := ← own.drop 8, ppem := (sizes[k]?.map (·.1)).getD 0, place := Sbix.placeOf d.originOffsetX d.originOffsetY corner?, hasOutline := corner?.isSome && Sbix.drawsOutline h.flags true }

/-- A glyph as pixels at one size (`ebdt#`, `cbdt#`): how many there are across and up, where they are from the origin of the glyph, how far the pen goes on, and what each of them is, row by row from the top; or a file in PNG. `ppem` is the
size of the font's images. What `EBSC` makes of them for another size has the metrics of that one in `place?`, and `target?` is how large it is then: a client scales the pixels themselves. -/
structure Pixels where
  ppem : Nat × Nat
  width : Nat
  height : Nat
  /-- Where it is for text in the direction that was asked for, if the font says that. -/
  place? : Option Bitmap.Placement
  isVertical : Bool := false
  target? : Option (Nat × Nat) := none
  /-- How many bits a pixel has; with 32 it is red, green, blue and alpha, each of 8 bits, and multiplied by alpha. -/
  bitDepth : Nat
  pixels : Array Nat := #[]
  png? : Option Bytes := none

deriving Inhabited

namespace Bitmap

/-- What is known of an image: where its bytes are and in which format, and its size, its place and its advance. -/
structure Image where
  format : Nat
  data : Bytes
  width : Nat
  height : Nat
  place? : Option Placement
deriving Inhabited

/-- The pixels of an image, row by row from the top, with what is left of some work. A component is an image of the same strike, put in with its top left corner at its offsets (`ebdt#table-structure`); what is black in one of them is black (`docs/open-points.md`).
A component that is not there, or that is a PNG, is no part of such a glyph.
[`ebdt#table-structure/12,14,15,17`] -/
def pixelsOf (imageOf : (glyph : Nat) → Read (Option Image)) (bitDepth : Nat) : (left work : Nat) → Image → Read (Array Nat × Option Bytes × Nat)
  | 0, _, _ => .error (.limit "components of a bitmap")
  | left + 1, work, i => do
    let work ← spend work (i.width * i.height + 1)
    match ← ImageData.read i.format i.data with
    | .png data => return (#[], some data, work)
    | .pixels format data =>
      let all ← (List.range i.height).flatMapM fun row => (List.range i.width).mapM fun column => do
        if bitDepth = 32 then
          let (r, g, b, a) ← colorAt data (isByteAligned format) i.width row column
          return ((r * 256 + g) * 256 + b) * 256 + a
        else valueAt data (isByteAligned format) bitDepth i.width row column
      return (all.toArray, none, work)
    | .components all =>
      let mut out := Array.replicate (i.width * i.height) 0
      let mut work := work
      for c in all do
        let some own ← imageOf c.glyphID | throw "a component of a bitmap that is not there"
        let (pixels, png?, left) ← pixelsOf imageOf bitDepth left work own
        if png?.isSome then throw "a component of a bitmap that is a PNG"
        work ← spend left (i.width * i.height)
        for row in [0:i.height] do
          for column in [0:i.width] do
            if let some (r, k) := componentAt c.xOffset c.yOffset own.width own.height row column then
              let value := pixels.getD (r * own.width + k) 0
              let at_ := row * i.width + column
              out := out.set! at_ (if bitDepth = 32 then over value (out.getD at_ 0) else max value (out.getD at_ 0))
      return (out, none, work)
where
  /-- A color over another one, both multiplied by their alphas. -/
  over (a b : Nat) : Nat :=
    let part (n k : Nat) : Nat := n / 256 ^ k % 256
    (List.range 4).foldl (fun sum k => sum + min 255 (part a k + (part b k * (255 - part a 0) + 127) / 255) * 256 ^ k) 0

end Bitmap

/-- The image of a glyph for a size in pixels, in the font's table of plain bitmaps or in that of color ones (`isColor`). Plain ones are for the sizes that the font has them for, which are its own or come from `EBSC` (`eblc#`, `ebsc#`), and a
glyph is drawn from its outline at any other size; color ones are scaled (`cbdt#scaling-behavior/3`). Of several strikes only those count that have the glyph.
[`cblc#/4,7,8,10,11`, `ebdt#format-5-metrics-in-eblc-bit-aligned-image-data-only/2`, `eblc#indexsubtablelist/1-4,6-8`, `eblc#table-structure/1,4-8,17,18,35,36,38`,
`recom#embedded-bitmaps/7,9`] -/
def Font.bitmapOf? (f : Font) (isColor : Bool) (glyph ppemX ppemY : Nat) (isVertical : Bool := false) : Read (Option Pixels) := do
  let some data ← f.table? (.of (if isColor then "CBDT" else "EBDT")) | return none
  let some place ← f.table? (.of (if isColor then "CBLC" else "EBLC")) | return none
  let sizes ← if isColor then do list (← Bitmap.CblcHeader.read place).bitmapSizes else do list (← Bitmap.EblcHeader.read place).bitmapSizes
  -- where the image of a glyph is in a strike, with the subtable that has it
  let placeOf (size : Bitmap.BitmapSize) (glyph : Nat) : Read (Option (Bitmap.IndexSubtable × Bitmap.ImagePlace)) := do
    for r in ← list (← size.indexSubtableListOffset.get).indexSubtableRecords do
      if !(r.firstGlyphIndex ≤ glyph && glyph ≤ r.lastGlyphIndex) then continue
      let t ← r.indexSubtableOffset.get
      let count := r.lastGlyphIndex + 1 - r.firstGlyphIndex
      let found? ← match t with
        | .format4 own => pure (((← list own.glyphArray).take own.numGlyphs).findIdx? (·.glyphID = glyph))
        | .format5 own => pure ((← list own.glyphIdArray).findIdx? (· = glyph))
        | _ => pure (some (glyph - r.firstGlyphIndex))
      let some k := found? | return none
      let image ← t.image count k
      if image.size = 0 then return none
      return some (t, image)
    return none
  let imageOf (size : Bitmap.BitmapSize) (glyph : Nat) : Read (Option Bitmap.Image) := do
    let some (t, image) ← placeOf size glyph | return none
    let own ← data.sub image.offset image.size
    let big (m : Bitmap.BigGlyphMetrics) : Nat × Nat × Option Bitmap.Placement := (m.width, m.height, some (m.place isVertical))
    let (width, height, place?) ← match image.format, t with
      | 1, _ | 2, _ | 8, _ | 17, _ => do let m ← Bitmap.SmallGlyphMetrics.read own; pure (m.width, m.height, m.place? size isVertical)
      | 6, _ | 7, _ | 9, _ | 18, _ => do pure (big (← Bitmap.BigGlyphMetrics.read own))
      | _, .format2 own => pure (big own.bigMetrics)
      | _, .format5 own => pure (big own.bigMetrics)
      | _, _ => throw "an image without metrics"
    return some { format := image.format, data := own, width, height, place? }
  -- of some strikes the first one that has the glyph: nothing that is wrong with another one counts
  let firstOf (all : List Bitmap.BitmapSize) : Read (Option Bitmap.BitmapSize) := do
    for s in all do
      if (← placeOf s glyph).isSome then return some s
    return none
  let own (x y : Nat) : List Bitmap.BitmapSize := sizes.filter fun s => s.ppemX = x && s.ppemY = y
  let found? : Option (Bitmap.BitmapSize × Option (Nat × Nat)) ← do
    if isColor then pure ((← firstOf ((Bitmap.strikesFor (sizes.map fun s => (s.ppemX, s.ppemY)) ppemX ppemY).filterMap (sizes[·]?))).map (·, none))
    else match ← firstOf (own ppemX ppemY) with
      | some s => pure (some (s, none))
      | none => match ← f.known? (.of "EBSC") Bitmap.ScalingTable.read with
        | some (_, t) => match ← t.substitute? ppemX ppemY with
          | some (x, y) => pure ((← firstOf (own x y)).map (·, some (ppemX, ppemY)))
          | none => pure none
        | none => pure none
  let some (size, target?) := found? | return none
  let some i ← imageOf size glyph | return none
  let (pixels, png?, _) ← Bitmap.pixelsOf (imageOf size) size.bitDepth 16 Bitmap.mostPixels i
  -- what a size takes from another one has metrics in its own proportion
  let wide (n : Int) : Int := if target?.isSome then Bitmap.scaled n ppemX size.ppemX else n
  let high (n : Int) : Int := if target?.isSome then Bitmap.scaled n ppemY size.ppemY else n
  let place? := i.place?.map fun p => { left := wide p.left, top := high p.top, advance := (if isVertical then high p.advance else wide p.advance).toNat : Bitmap.Placement }
  return some { ppem := (size.ppemX, size.ppemY), width := i.width, height := i.height, place?, isVertical, target?, bitDepth := size.bitDepth, pixels, png? }

/-! ## Signatures -/

/-- What the signatures of a font say: whether one more can be put on it, the signatures themselves, and the bytes that they are about (`dsig#table-structure`), which are those of the font without them. -/
structure Signatures where
  canBeSigned : Bool
  signatures : List (List Nat)
  content : ByteArray
deriving Inhabited

private def signaturesOf (h : Dsig.DsigHeader) : Read (List (List Nat)) := do
  (← list h.signatureRecords).mapM fun r => do match ← r.signatureBlockOffset.get with
    | .format1 s => return (← s.signature.toArray).toList

/-- The same for a file with several fonts, whose header says where its signature is (`dsig#signatures-for-font-collection-files/11`): it is about all of the file.
[`dsig#signatures-for-font-collection-files/2,10`, `otff#ttc-header/4`] -/
def signaturesOfCollection? (file : ByteArray) : Read (Option Signatures) := do
  let b := Bytes.ofFile file
  if (← Tag.shape.read b 0) ≠ .of "ttcf" then return none
  let h ← TTCHeader.read b
  let (some tag, some size, some at_) := (h.dsigTag, h.dsigLength, h.dsigOffset) | return none
  if tag ≠ (Tag.of "DSIG").code || size = 0 then return none
  let t ← Dsig.DsigHeader.read (← b.sub at_ size)
  if at_ + size < file.size then throw "a signature of a collection that is not its last table"
  return some { canBeSigned := Dsig.canBeSigned t.flags, signatures := ← signaturesOf t, content := Dsig.signedCollection file (12 + 4 * h.numFonts) at_ t.flags }

/-- [`dsig#table-structure/8,9`] -/
def Font.signatures? (f : Font) : Read (Option Signatures) := do
  let some (_, h) ← f.known? (.of "DSIG") Dsig.DsigHeader.read | return none
  let own ← signaturesOf h
  let tables ← (f.tables.toList.mergeSort fun a b => a.offset ≤ b.offset).mapM fun r => return (r.tableTag, (← f.file.sub r.offset r.length).toByteArray)
  return some { canBeSigned := Dsig.canBeSigned h.flags, signatures := own, content := Dsig.signedContent tables f.sfntVersion h.flags }

end Fonts
