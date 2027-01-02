import Fonts.Rules.Variations
import Fonts.Table.Merg

/-!
# Rules for the tables that every font has

What the pages of `head`, `hhea`, `hmtx`, `loca`, `glyf`, `cmap`, `name`, `post`, `gasp`, `hdmx`, `LTSH`, `VDMX`, `kern`, `cvt `, `CPAL`, `meta`,
`DSIG`, `sbix`, `VORG`, `vhea`, `vmtx`, `MERG`, `MATH`, `PCLT` and the bitmaps ask of a font.
-/

namespace Fonts.Rules

/-- The box of every glyph that has contours, with its left side bearing.
[`head#/3,16`, `hhea#/3`] -/
def boxes (f : Font) : Read (List (GlyphHeader × Metric)) := do
  let some g ← f.glyphs? | return []
  let metrics ← f.horizontalMetrics
  (← descriptions g).filterMapM fun (glyph, d) => do
    if d.header.numberOfContours = 0 then return none else return some (d.header, ← metrics.get glyph)

/-- A font with TrueType outlines, its boxes and `head`. -/
def boxed? (f : Font) : Read (Option (List (GlyphHeader × Metric) × Head)) := do
  if hasTrueType f && has f "hmtx" then return some (← boxes f, ← f.head) else return none

private def smallest (l : List Int) : Option Int := l.min?
private def largest (l : List Int) : Option Int := l.max?

/-- [`glyf#glyph-headers/10`, `head#/15`, `head/table/20-23`, `hhea/table/9`, `hmtx#/9,10,32,33`, `hvar#/13`, `otvaroverview#variation-data-tables-and-miscellaneous-requirements/53,54,56`] -/
def ofHead : List Rule := [
  .about boxed? "head#/2" (fun _ (all, h) => pure <| all.isEmpty ||
    (smallest (all.map (·.1.xMin)) = some h.xMin && smallest (all.map (·.1.yMin)) = some h.yMin &&
     largest (all.map (·.1.xMax)) = some h.xMax && largest (all.map (·.1.yMax)) = some h.yMax)) .should,
  .about (fun f => do return (← os2? f).bind fun t => (f.head.toOption).map (t, ·)) "head#/17" fun _ (t, h) => do
    -- bold is bit 5 of the one and bit 0 of the other, italic bit 0 and bit 1
    return (t.fsSelection / 32 % 2 = h.macStyle % 2) && (t.fsSelection % 2 = h.macStyle / 2 % 2),
  .about boxed? "head#/24" fun _ (all, h) => pure <| h.flags / 2 % 2 = 0 || all.all fun (box, m) => box.xMin = m.bearing,
  .about (fun f => if isVariable f then boxed? f else return none) "head#/25" fun _ (all, h) => pure <|
    h.flags / 2 % 2 = 1 && all.all fun (box, m) => box.xMin = m.bearing,
  .about variableHead? "head#/26" fun _ h => return h.flags / 32 % 2 = 0,
  .about (fun f => do return (← boxed? f).map (·.1)) "hhea#/2" (fun f all => do
    let h ← f.hhea
    return all.isEmpty || (smallest (all.map fun (_, m) => m.bearing) = some h.minLeftSideBearing &&
      smallest (all.map fun (b, m) => m.advance - (m.bearing + b.xMax - b.xMin)) = some h.minRightSideBearing &&
      largest (all.map fun (b, m) => m.bearing + (b.xMax - b.xMin)) = some h.xMaxExtent)) .should,
  .about (fun f => if has f "hhea" then some <$> f.hhea else return none) "hhea#/4" fun _ h =>
    return h.reserved₁ = 0 && h.reserved₂ = 0 && h.reserved₃ = 0 && h.reserved₄ = 0,
  .about trueType? "hmtx#/37" (fun f g => do
    let metrics ← f.horizontalMetrics
    (List.range g.numGlyphs).allM fun glyph => return (← g.location glyph).2 ≠ 0 || (← metrics.get glyph).bearing = 0) .should,
  needs "hmtx#/16" (fun f => has f "hhea" || has f "head") ["hmtx"],
  .about (fun f => if has f "CFF " || has f "CFF2" then some <$> f.maxp else return none) "maxp#/2" fun _ (t, more) =>
    return t.version = 0x00005000 && more.isNone,
  .about (fun f => if hasTrueType f then some <$> f.maxp else return none) "maxp#/3" fun _ (t, more) =>
    return t.version = 0x00010000 && more.isSome]

/-- [`glyf#composite-glyph-description/22`] -/
def ofGlyphs : List Rule := [
  needs "glyf#table-organization/6" hasTrueType ["loca", "maxp"],
  .about trueType? "loca#/3" fun _ g => return isChain (· ≤ ·) (← list g.offsets),
  .about trueType? "glyf#composite-glyph-description/11" (fun _ g => do
    let all ← descriptions g
    let isComposite (glyph : Nat) : Bool := all.any fun (k, d) => k = glyph && d.shape matches .composite _
    return all.all fun (_, d) => match d.shape with
      | .composite c => c.components.toList.all fun p => !isComposite p.glyph
      | .simple _ => true) .should,
  .about trueType? "glyf#composite-glyph-description/38" fun _ g => do
    return (← descriptions g).all fun (_, d) => match d.shape with
      | .composite c => c.components.toList.head?.all fun p => Fonts.has p.flags TrueType.ComponentFlag.ARGS_ARE_XY_VALUES
      | .simple _ => true,
  .about trueType? "glyf#composite-glyph-description/76" fun _ g => do
    return (← descriptions g).all fun (_, d) => match d.shape with
      | .composite c => c.components.toList.all fun p => !(p.scaledComponentOffset && p.unscaledComponentOffset)
      | .simple _ => true,
  .about (fun f => do return (← trueType? f).bind fun g => (f.glyphVariations?.toOption.join).map (g, ·)) "gvar#point-numbers-and-processing-for-composite-glyphs/17" (fun _ (g, v) => do
    (← descriptions g).allM fun (glyph, d) => do match d.shape with
      | .simple _ => return true
      | .composite c =>
        -- no variation names a component that is placed by points, and one that is for all of them leaves it where it is
        let byPoints := (List.range c.components.size).filter fun k => !(c.components[k]?.any fun p => Fonts.has p.flags TrueType.ComponentFlag.ARGS_ARE_XY_VALUES)
        (← v.read (← v.data glyph)).toList.allM fun t => do
          let (points?, all) ← t.deltas (c.components.size + 4) 2
          return match points? with
            | some points => points.toList.all (!byPoints.contains ·)
            | none => byPoints.all fun k => all.all fun deltas => deltas[k]? = some 0) .should,
  .about trueType? "glyf#composite-glyph-description/2" (fun _ g => do
    return (← descriptions g).all fun (_, d) => d.header.numberOfContours ≥ -1) .should]

/-! ## Characters and names -/

/-- [`cmap#encoding-records-and-encodings/5`, `cmap#format-4-segment-mapping-to-delta-values/10,13`] -/
def ofCharacters : List Rule :=
  let records? (f : Font) : Read (Option (List Cmap.EncodingRecord)) := do (← cmap? f).mapM fun h => list h.encodingRecords
  let formats (own : List Cmap.EncodingRecord) : Read (List (Nat × Nat × Nat)) := own.filterMapM fun r => do
    -- the format is the first field of every mapping
    return some (r.platformID, r.encodingID, ← (← r.subtableOffset.bytes).u16 0)
  -- the groups of the mappings in format 8, or of those in format 12 and in format 13, which has the structure of 12
  let groups? (isMixed : Bool) (f : Font) : Read (Option (List (List (Nat × Nat)))) := do
    let some own ← records? f | return none
    some <$> own.filterMapM fun r => do
      match r.subtableOffset.get with
      | .ok (.format8 t) => if isMixed then return some ((← list t.groups).map fun g => (g.startCharCode, g.endCharCode)) else return none
      | .ok (.format12 t) => if isMixed then return none else return some ((← list t.groups).map fun g => (g.startCharCode, g.endCharCode))
      | .ok (.format13 t) => if isMixed then return none else return some ((← list t.groups).map fun g => (g.startCharCode, g.endCharCode))
      | .ok _ | .error (.version _) => return none
      | .error why => .error why
  let selectors? (f : Font) : Read (Option Cmap.SubtableFormat14) := do
    let some own ← records? f | return none
    match own.findSome? fun r => match r.subtableOffset.get with | .ok (.format14 t) => some t | _ => none with
    | some t => return some t
    | none => return none
  let segments? (f : Font) : Read (Option (List Cmap.SubtableFormat4)) := do
    let some own ← records? f | return none
    return some (own.filterMap fun r => match r.subtableOffset.get with | .ok (.format4 t) => some t | _ => none)
  [.about records? "cmap#encoding-records-and-encodings/4" fun _ own => do
      -- none is there twice
      let keys ← own.mapM fun r => return [r.platformID, r.encodingID, ← languageOf r]
      return isChain (fun a b => List.lt a b) keys,
   .about records? "cmap#platform-ids/2" fun _ own => return own.all fun r => r.platformID ≤ 4 || (240 ≤ r.platformID && r.platformID ≤ 255),
   .about records? "cmap#encoding-records-and-encodings/9" (fun _ own => do
      let all ← formats own
      let isBmp : Nat × Nat × Nat → Bool := fun (p, e, _) => [(3, 1), (0, 3)].contains (p, e)
      return !((all.filter isBmp).any (·.2.2 = 4) && (all.filter isBmp).any (·.2.2 = 6))) .should,
   .about records? "cmap#encoding-records-and-encodings/10" (fun _ own => do
      let all ← formats own
      let isFull : Nat × Nat × Nat → Bool := fun (p, e, _) => [(3, 10), (0, 4)].contains (p, e)
      return !((all.filter isFull).any (·.2.2 = 10) && (all.filter isFull).any (·.2.2 = 12))) .should,
   .about records? "cmap#unicode-platform-platform-id--0/3" (fun _ own => return (← formats own).all fun (p, e, k) => (p, e) ≠ (0, 3) || [4, 6].contains k) .should,
   .about records? "cmap#unicode-platform-platform-id--0/4" (fun _ own => return (← formats own).all fun (p, e, k) => (p, e) ≠ (0, 4) || [10, 12].contains k) .should,
   .about records? "cmap#unicode-platform-platform-id--0/6" fun _ own => return (← formats own).all fun (p, e, k) => (k = 14) = ((p, e) = (0, 5)),
   .about records? "cmap#unicode-platform-platform-id--0/7" (fun _ own => return (← formats own).all fun (p, e, k) => (k = 13) = ((p, e) = (0, 6))) .should,
   .about records? "cmap#windows-platform-platform-id--3/5" fun _ own => return (← formats own).all fun (p, e, k) => (p, e) ≠ (3, 1) || k = 4,
   .about records? "cmap#windows-platform-platform-id--3/7" fun _ own => return (← formats own).all fun (p, e, k) => (p, e) ≠ (3, 10) || k = 12,
   .about records? "cmap#use-of-the-language-field-in-cmap-subtables/2" fun _ own => (own.filter (·.platformID ≠ Platform.macintosh)).allM fun r => return (← languageOf r) = 0,
   .about segments? "cmap#format-4-segment-mapping-to-delta-values/28" fun _ all => all.allM fun t => do
      return (← list t.endCode).getLast? = some 0xFFFF && (← list t.startCode).getLast? = some 0xFFFF,
   .about segments? "cmap#format-4-segment-mapping-to-delta-values/23" (fun _ all => return all.all fun t =>
      let count := t.segCountX2 / 2
      let largest := 2 * 2 ^ count.log2
      (t.searchRange, t.entrySelector, t.rangeShift) = (largest, count.log2, 2 * count - largest)) .should,
   .about (groups? false) "cmap#format-12-segmented-coverage/9" fun _ all => return all.all fun own => isChain (fun a b => a.1 < b.1) own,
   .about (groups? false) "cmap#format-12-segmented-coverage/10" fun _ all => return all.all fun own => isChain (fun a b => a.2 < b.1) own,
   .about (groups? true) "cmap#format-8-mixed-16-bit-and-32-bit-coverage/13" fun _ all => return all.all fun own => isChain (fun a b => a.1 < b.1) own,
   .about (groups? true) "cmap#format-8-mixed-16-bit-and-32-bit-coverage/14" fun _ all => return all.all fun own => isChain (fun a b => a.2 < b.1) own,
   .about selectors? "cmap#default-uvs-table/5" fun _ t => do
      (← list t.varSelector).allM fun r => do
        let some d ← r.defaultUVSOffset.get? | return true
        return (← list d.ranges).all fun x => x.startUnicodeValue + x.additionalCount ≤ 0xFFFFFF,
   .about selectors? "cmap#default-uvs-table/7" fun _ t => do
      (← list t.varSelector).allM fun r => do
        let some d ← r.defaultUVSOffset.get? | return true
        return isChain (fun a b => a.startUnicodeValue + a.additionalCount < b.startUnicodeValue) (← list d.ranges)]

/-- The identity of a string: its platform, encoding, language and what it is. -/
private def key (r : Name.NameRecord) : List Nat := [r.platformID, r.encodingID, r.languageID, r.nameID]

/-- [`name#naming-table-version-0/2`, `name#platform-encoding-and-language/9,10`, `name#windows-encoding-ids/4`, `post#overview/4`, `recom#post-table/1`] -/
def ofNames : List Rule := [
  .about names? "name#name-records/7" fun _ t => return isChain (fun a b => List.le (key a) (key b)) (← list t.nameRecord),
  .about names? "name#platform-encoding-and-language/8" fun _ t => do
    return t.version ≠ 0 || (← list t.nameRecord).all fun r => r.languageID < 0x8000 || (240 ≤ r.platformID && r.platformID ≤ 255),
  .about names? "name#naming-table-version-1/15" (fun _ t => do
    return (← list t.nameRecord).all fun r => r.languageID < 0x8000 + t.langTagCount.getD 0 || (240 ≤ r.platformID && r.platformID ≤ 255)) .should,
  .about names? "name#naming-table-version-1/9" fun _ t => do
    let some all := t.langTagRecord | return true
    (← list all).allM fun r => return (← units? r.langTagOffset r.length).any isUtf16,
  .about names? "name#unicode-platform-platform-id--0/10" fun _ t => do
    ((← list t.nameRecord).filter (·.platformID = Platform.unicode)).allM fun r => return (← units? r.stringOffset r.length).any isUtf16,
  .about names? "name#windows-encoding-ids/3" (fun f t => do
    let isSymbol := (← cmap? f).any fun h => match list h.encodingRecords with
      | .ok all => all.any fun r => (r.platformID, r.encodingID) = (3, 0)
      | .error _ => false
    let own := (← list t.nameRecord).filter (·.platformID = Platform.windows)
    return own.all fun r => r.encodingID = (if isSymbol then 0 else 1) || r.encodingID = 10) .should,
  .about (fun f => return (← f.known? (.of "post") Post.PostHeader.read).map (·.2)) "post#overview/6" fun f t => return !has f "CFF " || t.version = 0x00030000,
  .about (fun f => return (← f.known? (.of "post") Post.PostHeader.read)) "post#version-20/18" fun _ (b, t) => do
    if t.version ≠ 0x00020000 then return true
    let own ← Post.PostNames.read (← b.drop 32)
    let data ← list own.stringData
    let rec lengths : (left : Nat) → List Nat → List Nat
      | 0, _ | _, [] => []
      | left + 1, n :: rest => n :: lengths left (rest.drop n)
    return (lengths data.length data).all (· ≤ 63)]

/-! ## Sizes and grids -/

def ofSizes : List Rule :=
  let gasp? (f : Font) : Read (Option Hints.GaspHeader) := return (← f.known? (.of "gasp") Hints.GaspHeader.read).map (·.2)
  let vdmx? (f : Font) : Read (Option Hints.VdmxHeader) := return (← f.known? (.of "VDMX") Hints.VdmxHeader.read).map (·.2)
  let hdmx? (f : Font) : Read (Option (Hints.HdmxHeader × Head)) := do
    let some b ← f.table? (.of "hdmx") | return none
    return some (← Hints.HdmxHeader.read (← f.numGlyphs) b, ← f.head)
  let kern? (f : Font) : Read (Option (List Hints.VDMXGroup)) := do (← vdmx? f).mapM fun h => do (← list h.vdmxGroupOffsets).mapM (·.get)
  [.about gasp? "gasp#gasp-table-formats/13" fun _ h => return isChain (fun a b => a.rangeMaxPPEM < b.rangeMaxPPEM) (← list h.gaspRanges),
   .about gasp? "gasp#gasp-table-formats/14" (fun _ h => return (← list h.gaspRanges).getLast?.all (·.rangeMaxPPEM = 0xFFFF)) .should,
   .about gasp? "gasp#/8" (fun _ h => return h.version = 1) .should,
   .about gasp? "gasp#gasp-table-and-opentype-font-variations/5" fun f h => do
      let some v ← f.mvar? | return true
      return (v.records.toList.filter fun r => (codes r.valueTag).take 3 = [0x67, 0x73, 0x70]).length < max 1 h.numRanges,
   .about hdmx? "hdmx#/7" (fun _ (_, head) => return head.flags / 16 % 2 = 1) .should,
   .about hdmx? "hdmx#/12" fun _ (t, _) => return isChain (fun a b => a.pixelSize < b.pixelSize) (← list t.records),
   .about (fun f => if has f "LTSH" then some <$> f.head else return none) "ltsh#/8" (fun _ h => return h.flags / 16 % 2 = 1) .should,
   .about vdmx? "vdmx#/10" fun _ h => do
      -- the ratio that is for all of them is the last one, if there is one
      return ((← list h.ratRange).dropLast).all fun r => !(r.xRatio = 0 && r.yStartRatio = 0 && r.yEndRatio = 0),
   .about vdmx? "vdmx#/18" fun _ h => return h.numRecs ≥ 1,
   .about vdmx? "vdmx#/21" (fun _ h => return h.version = 1) .should,
   .about kern? "vdmx#/25" fun _ all => all.allM fun g => return isChain (fun a b => a.yPelHeight < b.yPelHeight) (← list g.entry),
   .about (fun f => f.table? (.of "cvt ")) "cvt#/3" fun _ b => return b.size % 2 = 0]

/-- The subtables of format 0 of `kern`. -/
def kernPairs (f : Font) : Read (Option (List Kern.KernSubtableFormat0)) := do
  let some (b, h) ← f.known? (.of "kern") Kern.KernHeader.read | return none
  let rec go : (left offset : Nat) → Read (List Kern.KernSubtableFormat0)
    | 0, _ => return []
    | left + 1, offset => do
      let t ← Kern.KernSubtableHeader.read b offset
      let rest ← go left (offset + t.length)
      if t.coverage / 0x100 = 0 then return (← Kern.KernSubtableFormat0.read b (offset + 6)) :: rest else return rest
  if h.version = 0 then some <$> go h.nTables 4 else return none

def ofKern : List Rule := [
  .about kernPairs "kern#format-0/6" fun _ all => all.allM fun t => do
    return isChain (fun a b => a.left * 0x10000 + a.right < b.left * 0x10000 + b.right) (← list t.kernPairs),
  .about kernPairs "kern#format-0/10" (fun _ all => return all.all fun t => t.nPairs = 0 || t.searchRange = 6 * 2 ^ t.nPairs.log2) .should]

/-! ## Colors, bitmaps, metadata and signatures -/

def ofOthers : List Rule :=
  let cpal? (f : Font) : Read (Option Cpal.Header) := return (← f.known? (.of "CPAL") Cpal.Header.read).map (·.2)
  let meta? (f : Font) : Read (Option Meta.MetaHeader) := return (← f.known? (.of "meta") Meta.MetaHeader.read).map (·.2)
  let sbix? (f : Font) : Read (Option (Sbix.Header × Nat)) := do
    let some b ← f.table? (.of "sbix") | return none
    let numGlyphs ← f.numGlyphs
    return some (← Sbix.Header.read numGlyphs b, numGlyphs)
  let vorg? (f : Font) : Read (Option Vorg) := return (← f.known? (.of "VORG") Vorg.read).map (·.2)
  -- the glyphs of `MERG` with their classes, in the order of the font
  let merg? (f : Font) : Read (Option (List (Nat × Nat × Nat))) := do
    let some (_, h) ← f.known? (.of "MERG") Merg.MergHeader.read | return none
    let some t ← h.offsetToClassDefOffsets.get? | return some []
    return some (← (← list t.classDefOffsets).mapM fun l => do Common.ClassDef.ranges (← l.get)).flatten
  [.about cpal? "cpal#/14" fun _ h => return h.numPalettes ≥ 1, .about cpal? "cpal#/15" fun _ h => return h.numPaletteEntries ≥ 1,
   .about cpal? "cpal#/16" fun _ h => return h.numPalettes ≥ 1 && h.numColorRecords ≥ 1,
   .about cpal? "cpal#/19" fun _ h => return (← list h.colorRecordIndices).foldl max 0 + h.numPaletteEntries ≤ h.numColorRecords,
   needs "cpal#colr-and-cpal/1" (has · "COLR") ["CPAL"],
   .about meta? "meta#metadata-tags/4" fun _ h => return (← list h.dataMaps).all fun r => hasTagCharacters r.tag,
   .about meta? "meta#metadata-tags/5" fun _ h => return (← list h.dataMaps).all fun r => hasSpacesAtEnd r.tag,
   .about meta? "meta#metadata-tags/6" fun _ h => return (← list h.dataMaps).all fun r =>
      (Registry.metadata.any fun (tag, _, _) => Tag.of tag = r.tag) || isPrivateTag r.tag,
   .about sbix? "sbix#header/2" (fun _ (h, _) => return h.flags % 2 = 1) .should,
   .about vorg? "vorg#vertical-origin-table-format/3" fun _ t => return isChain (fun a b => a.glyphIndex < b.glyphIndex) (← list t.vertOriginYMetrics),
   needs "vorg#/5" (has · "VORG") ["vhea", "vmtx"],
   .about head? "glyphformatcomparison#/2" fun f _ => return ["glyf", "CFF ", "CFF2"].any (has f),
   .about (fun f => if has f "vhea" && has f "vmtx" then return (← f.vhea?).bind fun h => (f.verticalMetrics?.toOption.join).map (h, ·) else return none)
      "vhea#overview/6" fun f (h, m) => do
      let all ← (List.range (← f.numGlyphs)).mapM m.get
      return (all.map (·.advance)).foldl max 0 = h.advanceHeightMax,
   .about (fun f => if has f "vhea" && has f "glyf" then return (← f.vhea?).bind fun h => (f.verticalMetrics?.toOption.join).map (h, ·) else return none)
      "vhea#overview/7" fun f (h, m) => do
      -- the page writes "minimum bottom" for the top (`docs/spec-issues/opentype-smallest-top-side-bearing.md`); the bearings are those of the glyphs that have an outline
      let some g ← f.glyphs? | return true
      let all ← ((← descriptions g).filter (·.2.header.numberOfContours ≠ 0)).mapM fun (glyph, _) => return (← m.get glyph).bearing
      return all.isEmpty || smallest all = some h.minTopSideBearing,
   -- a glyph can be in two of them only when two ranges have it
   .about merg? "merg#table-formats/16" fun _ all => pure <| (all.mergeSort fun a b => a.1 ≤ b.1) |> isChain fun a b => a.2.1 < b.1,
   .about merg? "merg#table-formats/17" fun _ all => return Merg.areInOrder all]

/-- The rules of all tables. -/
def tables : List Rule := ofHead ++ ofGlyphs ++ ofCharacters ++ ofNames ++ ofSizes ++ ofKern ++ ofOthers

/-- Every rule, and what a font says of each. -/
def all : List Rule := tables ++ variations

end Fonts.Rules
