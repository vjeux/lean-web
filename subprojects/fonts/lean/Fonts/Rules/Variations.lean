import Fonts.Rules.Rule

/-!
# Rules for variable fonts

What `fvar`, `avar`, `STAT`, the tables of variations and the pages about axes ask of a font.
-/

namespace Fonts.Rules

private def variableWith (tag : String) (f : Font) : Bool := isVariable f && has f tag

/-- The values that a registered axis can have, in 1/65536: more than one number and less than another, or with these.
[`fvar#variationaxisrecord/5,6`] -/
def ranges : List (String × Int × Int × String) := [
  ("ital", 0, 0x10000, "dvaraxistag_ital#axis-definition/4"), ("opsz", 1, 0x7FFFFFFF, "dvaraxistag_opsz#axis-definition/4"),
  ("slnt", -90 * 0x10000 + 1, 90 * 0x10000 - 1, "dvaraxistag_slnt#axis-definition/4"),
  ("wdth", 1, 0x7FFFFFFF, "dvaraxistag_wdth#axis-definition/4"), ("wght", 0x10000, 1000 * 0x10000, "dvaraxistag_wght#axis-definition/4")]

/-- The default of an axis of `fvar`. -/
def defaultOf (s : VariationSpace) (tag : String) : Option Int := (s.axes.toList.find? (·.axisTag = .of tag)).map (·.defaultValue)

def axisRanges : List Rule := ranges.map fun (tag, low, high, source) => .about fvar? source fun _ s =>
  return s.axes.toList.all fun a => a.axisTag ≠ .of tag || (low ≤ a.minValue && a.maxValue ≤ high)

/-- The instances of a font, each with whether it is the default. -/
def namedInstances (s : VariationSpace) : Read (List (InstanceRecord × List Int × Bool)) := do
  (← list s.instances).mapM fun r => do
    let own ← list r.coordinates.coordinates
    return (r, own, own = s.axes.toList.map (·.defaultValue))

/-- Whether a name of the font has one of some numbers, or the same strings as the name with one of them. -/
def sameName (f : Font) (id : Nat) (others : List Nat) : Read Bool := do
  if others.contains id then return true
  let some t ← names? f | return false
  let all ← list t.nameRecord
  let bytes (r : Name.NameRecord) : Read (List Nat) := do
    let b ← r.stringOffset.bytes
    (List.range r.length).mapM b.u8
  let own := all.filter (·.nameID = id)
  others.anyM fun other => do
    if own.isEmpty then return false
    own.allM fun r => match all.find? fun q => q.nameID = other && [q.platformID, q.encodingID, q.languageID] = [r.platformID, r.encodingID, r.languageID] with
      | some q => return (← bytes r) = (← bytes q)
      | none => return false

def ofFvar : List Rule := [
  .about fvar? "fvar#variationaxisrecord/11" fun _ s => return s.axes.toList.all fun a => isNarrowTag a.axisTag,
  -- a tag that nobody has registered is a foundry's
  .about fvar? "dvaraxisreg#syntactic-requirements-for-design-variation-axis-tags/7" fun _ s => pure <| s.axes.toList.all fun a =>
      (Registry.axes.any fun (tag, _) => Tag.of tag = a.axisTag) || isPrivateTag a.axisTag,
  .about fvar? "fvar#variationaxisrecord/26" fun _ s => return s.axes.toList.all fun a => isOwnName a.axisNameID,
  .about fvar? "fvar#instancerecord/8" fun _ s => return (← namedInstances s).all fun (r, _, _) => [2, 17].contains r.subfamilyNameID || isOwnName r.subfamilyNameID,
  .about fvar? "fvar#instancerecord/9" (fun _ s => return (← namedInstances s).all fun (r, _, isDefault) => ![2, 17].contains r.subfamilyNameID || isDefault) .should,
  .about fvar? "fvar#instancerecord/11" fun _ s => return (← namedInstances s).all fun (r, _, _) => r.postScriptNameID.all fun id => [6, 0xFFFF].contains id || isOwnName id,
  .about fvar? "fvar#instancerecord/13" (fun _ s => return (← namedInstances s).all fun (r, _, isDefault) => r.postScriptNameID ≠ some 6 || isDefault) .should,
  .about fvar? "fvar#instancerecord/14" (fun _ s => do
    let own ← namedInstances s
    return isDistinct (own.map (·.2.1)) && isDistinct (own.map (·.1.subfamilyNameID)) &&
      isDistinct ((own.filterMap (·.1.postScriptNameID)).filter (· ≠ 0xFFFF))) .should,
  .about fvar? "fvar#instancerecord/19" (fun f s => do
    (← namedInstances s).allM fun (r, _, isDefault) => if isDefault then sameName f r.subfamilyNameID [2, 17] else return true) .should,
  .about fvar? "fvar#instancerecord/20" (fun f s => do
    (← namedInstances s).allM fun (r, _, isDefault) => match r.postScriptNameID with
      | some id => if isDefault then sameName f id [6] else return true
      | none => return true) .should,
  .about (α := Fvar) Font.fvar? "fvar#fvar-header/10" fun _ t => return t.axisCount > 0,
  .about (α := Fvar) Font.fvar? "fvar#instancerecord/6" fun _ t => return t.instanceSize = 4 * t.axisCount + 4 || t.instanceSize = 4 * t.axisCount + 6,
  -- the metrics of a font agree with the defaults of its axes
  .about (fun f => do if has f "OS/2" then fvar? f else return none) "dvaraxistag_wght#additional-information/5" fun f s => do
    let own ← f.os2?
    return own.all fun t => (defaultOf s "wght").all (· = (t.base.usWeightClass : Int) * 0x10000),
  .about (fun f => do if has f "OS/2" then fvar? f else return none) "dvaraxistag_wdth#additional-information/9" fun f s => do
    let own ← f.os2?
    return own.all fun t => (defaultOf s "wdth").all fun width => widthClassOf (width / 0x10000 : Rat) = t.base.usWidthClass,
  .about (fun f => do if has f "post" then fvar? f else return none) "dvaraxistag_slnt#additional-information/10" fun f s => do
    let own ← f.known? (.of "post") Post.PostHeader.read
    return own.all fun (_, t) => (defaultOf s "slnt").all (· = t.italicAngle)]
where
  /-- The width class of a value on `wdth` (`os2#uswidthclass`, `dvaraxistag_wdth#additional-information`): between two of the percentages it is between their classes, and then it is rounded. The
  page doesn't say how: here a half goes up (`docs/open-points.md`). -/
  widthClassOf (width : Rat) : Nat :=
    let rec go : List (Nat × Rat) → Rat
      | (a, low) :: (b, high) :: rest => if width ≤ high then a + max 0 (width - low) / (high - low) else go ((b, high) :: rest)
      | [(a, _)] => a
      | [] => 0
    (go [(1, 50), (2, 625 / 10), (3, 75), (4, 875 / 10), (5, 100), (6, 1125 / 10), (7, 125), (8, 150), (9, 200)] + 1 / 2).floor.toNat

def ofAvar : List Rule :=
  let maps? (f : Font) : Read (Option (List (List AxisValueMap))) := do
    (← f.avar?).mapM fun t => t.axisSegmentMaps.toList.mapM fun m => list m.axisValueMaps
  [.about maps? "avar#table-formats/6" fun _ all => pure <| all.all fun maps =>
      maps.isEmpty || [(-0x4000, -0x4000), (0, 0), (0x4000, 0x4000)].all fun (a, b) => maps.any fun m => m.fromCoordinate = a && m.toCoordinate = b,
   .about maps? "avar#table-formats/9" fun _ all => return all.all fun maps => isChain (fun a b => a.fromCoordinate < b.fromCoordinate) maps,
   .about maps? "avar#table-formats/11" fun _ all => return all.all fun maps => isChain (fun a b => a.toCoordinate ≤ b.toCoordinate) maps]

/-! ## `STAT` -/

/-- An axis value table as the values that it is for: an axis with its value, and the range of format 2. -/
structure AxisLabel where
  format : Nat
  values : List (Nat × Int)
  range? : Option (Int × Int) := none
  flags : Nat
  name : Nat
deriving Repr, DecidableEq, Inhabited

def axes (h : Stat.Header) : Read (List Stat.AxisRecord) := do
  match ← h.designAxesOffset.get? with
  | some t => list t.designAxes
  | none => return []

/-- The labels of a font. A table whose format is not known is passed over (`stat#axis-value-tables`).
[`stat#axis-value-tables/1,31,34,35`] -/
def labels (h : Stat.Header) : Read (List AxisLabel) := do
  let some t ← h.offsetToAxisValueOffsets.get? | return []
  (← list t.axisValueOffsets).filterMapM fun l => do
    let table ← match l.get with
      | .error (.version _) => return none
      | r => r
    some <$> match table with
    | .format1 v => return { format := 1, values := [(v.axisIndex, v.value)], flags := v.flags, name := v.valueNameID }
    | .format2 v => return { format := 2, values := [(v.axisIndex, v.nominalValue)], range? := some (v.rangeMinValue, v.rangeMaxValue)
                             flags := v.flags, name := v.valueNameID }
    | .format3 v => return { format := 3, values := [(v.axisIndex, v.value)], flags := v.flags, name := v.valueNameID }
    | .format4 v => return { format := 4, values := (← list v.axisValues).map fun a => (a.axisIndex, a.value), flags := v.flags, name := v.valueNameID }

private def pairs {α : Type} (l : List α) : List (α × α) := l.zipIdx.flatMap fun (a, k) => (l.drop (k + 1)).map (a, ·)

/-- [`fvar#/17`, `stat#axis-value-tables/6,50,52`, `stat#flags/16,17`] -/
def ofStat : List Rule :=
  let labels? (f : Font) : Read (Option (List AxisLabel)) := do (← stat? f).mapM labels
  let axes? (f : Font) : Read (Option (List Stat.AxisRecord)) := do (← stat? f).mapM axes
  let both? (f : Font) : Read (Option (List Stat.AxisRecord × VariationSpace)) := do
    let some own ← axes? f | return none
    return (← fvar? f).map (own, ·)
  let same (a b : Nat) (x y : AxisLabel) : Bool := (x.format = a && y.format = b) || (x.format = b && y.format = a)
  let axis (x : AxisLabel) : Option Nat := x.values.head?.map (·.1)
  let value (x : AxisLabel) : Option Int := x.values.head?.map (·.2)
  let inside (v : Int) (r : Int × Int) : Bool := r.1 < v && v < r.2
  let overlap (a b : Int × Int) : Bool := max a.1 b.1 < min a.2 b.2
  -- the values of a combination can be in any order (`stat#axis-value-table-format-4/4`)
  let inOrder (values : List (Nat × Int)) : List (Nat × Int) := values.mergeSort fun a b => a.1 < b.1 || (a.1 = b.1 && a.2 ≤ b.2)
  [needs "stat#introduction/18" isVariable ["STAT"],
   .about axes? "stat#axis-records/3" fun _ own => return own.all (isNarrowTag ·.axisTag),
   .about axes? "stat#axis-records/4" (fun _ own => return isDistinct (own.map (·.axisTag))) .should,
   .about axes? "stat#axis-records/7" fun _ own => return own.all fun a => a.axisNameID < 26 || isOwnName a.axisNameID,
   .about both? "stat#axis-records/8" fun _ (own, s) => return s.axes.toList.all fun a => own.any fun r => r.axisTag = a.axisTag && r.axisNameID = a.axisNameID,
   .about both? "fvar#/18" fun f (own, s) => do
    -- the place of each named instance on each axis has a label: one for this value, where a range has its nominal value for that (`stat#axis-value-table-format-2`), or one for a combination of values
    -- that the instance has all of
    let some h ← stat? f | return true
    let all ← labels h
    return (← namedInstances s).all fun (_, place, _) =>
      let at_ := (s.axes.toList.map (·.axisTag.code)).zip place
      let isHere (x : AxisLabel) : Bool := x.values.all fun (k, value) => ((own[k]?).bind fun r => at_.lookup r.axisTag.code).all (· = value)
      at_.all fun (tag, _) => all.any fun x => isHere x && x.values.any fun (k, _) => own[k]?.any (·.axisTag.code = tag),
   .about labels? "stat#axis-value-tables/38" fun _ own => return own.all fun x => x.name < 26 || isOwnName x.name,
   .about labels? "stat#axis-value-tables/46" (fun _ own => return (pairs own).all fun (x, y) => x.format ≠ y.format || inOrder x.values ≠ inOrder y.values) .should,
   .about labels? "stat#axis-value-tables/47" (fun _ own => return (pairs own).all fun (x, y) => !same 1 3 x y || x.values ≠ y.values) .should,
   .about labels? "stat#axis-value-tables/48" (fun _ own => pure <| (pairs own).all fun (x, y) => !same 1 2 x y || axis x ≠ axis y ||
      (match x.range?, y.range? with
       | some r, none => (value y).all (!inside · r)
       | none, some r => (value x).all (!inside · r)
       | _, _ => true)) .should,
   .about labels? "stat#axis-value-tables/49" (fun _ own => return (pairs own).all fun (x, y) => !same 1 2 x y || x.values ≠ y.values) .should,
   .about labels? "stat#axis-value-tables/51" fun _ own => return (pairs own).all fun (x, y) => !same 2 3 x y || x.values ≠ y.values || (x.flags = y.flags && x.name = y.name),
   .about labels? "stat#axis-value-tables/53" (fun _ own => return own.all fun x => x.format ≠ 4 || x.values.length > 1 || own.all fun y => y.format = 4 || x.values ≠ y.values) .should,
   .about labels? "stat#axis-value-table-format-2/11" (fun _ own => pure <| (pairs own).all fun (x, y) => match x.range?, y.range? with
      | some a, some b => axis x ≠ axis y || !overlap a b
      | _, _ => true) .should,
   .about labels? "stat#axis-value-table-format-2/13" (fun _ own => pure <| (pairs own).all fun (x, y) => match x.range?, y.range? with
      | some a, some b => axis x ≠ axis y || !(a.2 = b.1 && value x = some a.2 && value y = some a.2 || b.2 = a.1 && value x = some b.2 && value y = some b.2)
      | _, _ => true) .should,
   .about labels? "stat#axis-value-table-format-4/2" (fun _ own => return own.all fun x => x.format ≠ 4 || x.values.length > 1) .should,
   .about labels? "stat#axis-value-table-format-4/4" fun _ own => return own.all fun x => isDistinct (x.values.map (·.1)),
   .about labels? "stat#flags/15" (fun f own => do
      -- of several tables for an axis one is about an older font, or the axis is one of the font's
      let varying := ((← fvar? f).map (·.axes.toList.map (·.axisTag))).getD []
      let tags := ((← axes? f).getD []).map (·.axisTag)
      let own := own.filter (·.format ≠ 4)
      return own.all fun x => (own.filter (axis · = axis x)).length = 1 || ((axis x).bind (tags[·]?)).any varying.contains ||
        own.any fun y => axis y = axis x && Fonts.has y.flags Stat.AxisValueFlag.OLDER_SIBLING_FONT_ATTRIBUTE) .should]

/-! ## The tables of variations -/

/-- The item variation stores of a font, each with the table that has it.
[`otvaroverview#variation-data-tables-and-miscellaneous-requirements/2-10,46,47,52`] -/
def stores (f : Font) : Read (List (String × ItemVariations)) := do
  let axisCount ← f.axisCount
  let read (tag : String) (place? : Option Place) : Read (List (String × ItemVariations)) := do
    let some p := place? | return []
    return ((← p.read? (ItemVariations.read · axisCount)).map (tag, ·)).toList
  let own := (← f.hvar?).toList.map (("HVAR", ·.store)) ++ (← f.vvar?).toList.map (("VVAR", ·.store)) ++ (← f.mvar?).toList.map (("MVAR", ·.store))
  let cff := ((← f.cff?).bind (·.variations?)).toList.map ("CFF2", ·)
  let gdef ← read "GDEF" ((← f.known? (.of "GDEF") Gdef.Header.read).bind fun (_, h) => h.itemVarStoreOffset.map (·.toPlace))
  let base ← read "BASE" ((← f.known? (.of "BASE") Base.Header.read).bind fun (_, h) => h.itemVarStoreOffset.map (·.toPlace))
  let colr ← read "COLR" ((← f.known? (.of "COLR") Colr.Header.read).bind fun (_, h) => h.itemVariationStoreOffset.map (·.toPlace))
  return own ++ cff ++ gdef ++ base ++ colr

def stores? (f : Font) : Read (Option (List (String × ItemVariations))) := do
  if isVariable f then return some (← stores f) else return none

def regions (f : Font) : Read (List RegionAxisCoordinates) := do
  (← stores f).flatMapM fun (_, v) => do (← list v.regions.variationRegions).flatMapM fun r => list r.regionAxes

def regions? (f : Font) : Read (Option (List RegionAxisCoordinates)) := do
  if isVariable f then return some (← regions f) else return none

def ofStores : List Rule := [
  .about regions? "otvarcommonformats#variation-regions/10" fun _ all => pure <| all.all fun r =>
    -0x4000 ≤ r.startCoord && r.startCoord ≤ r.peakCoord && r.peakCoord ≤ r.endCoord && r.endCoord ≤ 0x4000,
  .about regions? "otvarcommonformats#variation-regions/11" fun _ all => pure <| all.all fun r =>
    r.peakCoord = 0 || (r.startCoord ≥ 0 && r.endCoord ≥ 0) || (r.startCoord ≤ 0 && r.endCoord ≤ 0),
  .about regions? "otvarcommonformats#variation-regions/17" (fun _ all => pure <| all.all fun r =>
    r.peakCoord ≠ 0 || (r.startCoord = 0 && r.endCoord = 0) || (r.startCoord = -0x4000 && r.endCoord = 0x4000)) .should,
  .about stores? "otvarcommonformats#variation-regions/6" fun _ all => return all.all (·.2.regions.regionCount < 0x8000),
  .about stores?
    "otvarcommonformats#item-variation-store-header-and-item-variation-data-subtables/14" (fun _ all =>
      return all.all fun (tag, v) => tag = "COLR" || v.data.toList.all fun d => d.all (·.wordDeltaCount < 0x8000)) .should,
  .about stores?
    "otvarcommonformats#item-variation-store-header-and-item-variation-data-subtables/15" fun _ all =>
      return all.all fun (_, v) => v.data.toList.all fun d => d.all fun d => d.wordDeltaCount % 0x8000 ≤ d.regionIndexCount,
  .about (fun f => if has f "gasp" then f.mvar? else return none) "mvar#value-tags/18" fun f v => do
    let some (_, h) ← f.known? (.of "gasp") Hints.GaspHeader.read | return true
    return (v.records.toList.filter fun r => (codes r.valueTag).take 3 = [0x67, 0x73, 0x70]).length < max 1 h.numRanges,
  .about (α := ValueVariations) Font.mvar? "mvar#table-formats/6" fun _ v => return isChain (fun a b => a.valueTag.code < b.valueTag.code) v.records.toList,
  .about (α := ValueVariations) Font.mvar? "mvar#value-tags/9" (fun _ v => pure <| v.records.toList.all fun r =>
      isPrivateTag r.valueTag || (Registry.metrics.any fun (tag, _, _) => Tag.of tag = r.valueTag)) .should,
  .about (α := ValueVariations) Font.mvar? "mvar#value-tags/11" fun _ v => pure <| v.records.toList.all fun r =>
      (Registry.metrics.any fun (tag, _, _) => Tag.of tag = r.valueTag) || isPrivateTag r.valueTag]

/-- Which tables go together in a variable font.
[`gvar#introduction/19`, `hvar#/12`, `hvar#related-and-co-requisite-tables/1`, `otvaroverview#variation-data-tables-and-miscellaneous-requirements/19,20,40,41`, `vvar#/13`,
`vvar#related-and-co-requisite-tables/1`] -/
def together : List Rule := [
  needs "fvar#/16" isVariable ["fvar", "STAT"], needs "mvar#/17" (has · "MVAR") ["fvar"],
  needs "cvar#/10" (has · "cvar") ["fvar", "cvt ", "glyf"],
  needs "hvar#related-and-co-requisite-tables/2" (has · "HVAR") ["fvar", "hmtx"],
  needs "hvar#related-and-co-requisite-tables/5" (variableWith "CFF2") ["HVAR"] .should,
  needs "hvar#/10" (variableWith "glyf") ["HVAR"] .should,
  needs "vvar#related-and-co-requisite-tables/2" (has · "VVAR") ["fvar", "vmtx"],
  needs "vvar#related-and-co-requisite-tables/5" (fun f => variableWith "CFF2" f && has f "vmtx") ["VVAR"] .should,
  needs "vvar#/11" (fun f => variableWith "glyf" f && has f "vmtx") ["VVAR"] .should,
  needs "otvaroverview#variation-data-tables-and-miscellaneous-requirements/18" isVariable ["fvar", "STAT"],
  needs "otvaroverview#variation-data-tables-and-miscellaneous-requirements/17" (fun f => isVariable f && has f "kern") ["GPOS"] .should,
  needs "otvaroverview#variation-data-tables-and-miscellaneous-requirements/43" (variableWith "CFF2") ["hmtx", "HVAR"],
  needs "otvaroverview#variation-data-tables-and-miscellaneous-requirements/44" (fun f => variableWith "CFF2" f && has f "vhea") ["vmtx", "VVAR"]]

/-- All of them. -/
def variations : List Rule := axisRanges ++ ofFvar ++ ofAvar ++ ofStat ++ ofStores ++ together

end Fonts.Rules
