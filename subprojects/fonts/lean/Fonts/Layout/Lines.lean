import Fonts.Gen.Base
import Fonts.Gen.Jstf
import Fonts.Gen.Gsub
import Fonts.Gen.Gpos
import Fonts.Layout.Position
import Fonts.Layout.Select

/-!
# Lines: baselines, extents and justification

What the pages `base` and `jstf` say: where the baselines of a script are, how far its glyphs reach, and what can be done to make a line
shorter or longer.
-/

namespace Fonts

open Layout Common

namespace Base

/-- A place on the axis across the line: a y coordinate for horizontal text and an x coordinate for vertical text (`base#basecoord-tables`).
Format 2 has it where a point of a glyph is after hinting, and otherwise the same as format 1 (`base#basecoord-format-1`,
`base#basecoord-format-2`); format 3 adds the correction for a size or an instance (`base#basecoord-format-3`,
`base#basecoord-format-3/4`). The variations are those of `BASE` (`base#itemvariationstore-table`,
`base#base-table-and-opentype-font-variations/5`), so `s` has them in the place of those of `GDEF`.
[`base#base-header/6`, `base#base-table-and-opentype-font-variations/6-8,19`, `base#base-table-organization/4,6`, `base#basecoord-format-2/3,4`, `base#basecoord-format-3/1,5,7`,
`base#basecoord-tables/1,3,4,8,9`, `base#basevalues-table/16`, `base#example-6-basecoordformat2-table/3`, `base#example-7-basecoordformat3-table/3`, `base#itemvariationstore-table/5`,
`base#minmax-extents/11`, `base#the-minmax-table-and-featminmax-record/4`] -/
def place (s : Setting) (isVertical : Bool) : BaseCoord → Read Rat
  | .format1 c => return c.coordinate
  | .format2 c => do
    let point ← s.pointOf c.referenceGlyph c.baseCoordPoint
    return (point.map fun (x, y) => if isVertical then x else y).getD c.coordinate
  | .format3 c => return c.coordinate + (← s.correction (if isVertical then s.xPpem? else s.yPpem?) c.deviceOffset)

/-- What `BASE` has for a script.
[`base#basescriptlist-table/2`] -/
def BaseScriptList.find (l : BaseScriptList) (scripts : List Tag) : Read (Option BaseScript) := do
  let records := (← l.baseScriptRecords.toArray).toList
  let some r := (scripts ++ [Tag.of "DFLT"]).findSome? fun tag => records.find? (·.baseScriptTag = tag) | return none
  r.baseScriptOffset.get?

/-- The baselines of a script by their tags, and the one that its glyphs are aligned on (`base#baseline-data`, `base#basetaglist-table/5`): there
is a place for each tag of the list (`base#basevalues-table/3,15`). A script without values has those that `DFLT` has. -/
structure Baselines where
  default? : Option Tag := none
  places : List (Tag × Rat) := []
deriving Repr, Inhabited

/-- [`base#axis-table/5`, `base#basescript-table/3,20`, `base#basevalues-table/1,2,5,14,21,22`] -/
def Axis.baselines (a : Axis) (s : Setting) (isVertical : Bool) (scripts : List Tag) : Read Baselines := do
  let some tags ← a.baseTagListOffset.get? | return {}
  let some list ← a.baseScriptListOffset.get? | return {}
  let some script ← list.find scripts | return {}
  let some values ← script.baseValuesOffset.get? | return {}
  let tags := (← tags.baselineTags.toArray).toList
  let places ← ((← values.baseCoordOffsets.toArray).toList.zip tags).mapM fun (l, tag) => return (tag, ← place s isVertical (← l.get))
  return { default? := tags[values.defaultBaselineIndex]?, places }

/-- By how much a glyph of one script is moved across the line to stand on the baseline of the script that the line is made for
(`base#baseline-values`): the baseline that is that of the glyph's own script, in the values of the main script and in its own, at the
sizes of the two. -/
def Baselines.shift (main own : Baselines) (mainScale ownScale : Rat) : Option Rat := do
  let tag ← own.default?
  let there ← main.places.find? (·.1 = tag)
  let here ← own.places.find? (·.1 = tag)
  return there.2 * mainScale - here.2 * ownScale

/-- How far glyphs reach from the lowest or leftmost to the highest or rightmost place, where the font says it. -/
structure Extent where
  min? : Option Rat := none
  max? : Option Rat := none
deriving Repr, DecidableEq, Inhabited

/-- How far the glyphs of a language with some features reach, by the steps of the page (`base#minmax-extents`,
`base#the-minmax-table-and-featminmax-record/15`): the values of the language, or else those of the script; and for each of the features that
has values of its own these in their place, the furthest of all (`base#minmax-extent-values`,
`base#the-minmax-table-and-featminmax-record/12`).
[`base#basescript-table/6,8,15,16,22`, `base#example-4b-minmax-extents-for-cyrillic-script-and-russian-language-feature/1`, `base#minmax-extent-values/1,4,5,7`, `base#minmax-extents/4-6`,
`base#the-minmax-table-and-featminmax-record/7-10,16-19`] -/
def Axis.extent (a : Axis) (s : Setting) (isVertical : Bool) (scripts languages features : List Tag) : Read Extent := do
  let some list ← a.baseScriptListOffset.get? | return {}
  let some script ← list.find scripts | return {}
  let records := (← script.baseLangSysRecords.toArray).toList
  let own := languages.findSome? fun tag => records.find? (·.baseLangSysTag = tag)
  let some table ← (match own with | some r => r.minMaxOffset.get? | none => script.defaultMinMaxOffset.get?) | return {}
  let read (l : Link BaseCoord) : Read (Option Rat) := do (← l.get?).mapM (place s isVertical)
  let usual : Extent := { min? := ← read table.minCoordOffset, max? := ← read table.maxCoordOffset }
  let more ← ((← table.featMinMaxRecords.toArray).toList.filter fun r => features.contains r.featureTag).mapM fun r =>
    return ({ min? := ← read r.minCoordOffset, max? := ← read r.maxCoordOffset } : Extent)
  let furthest (of : Extent → Option Rat) (pick : Rat → Rat → Rat) (usual : Option Rat) : Option Rat :=
    match more.filterMap of with
    | [] => usual
    | x :: rest => some (rest.foldl pick x)
  return { min? := furthest (·.min?) min usual.min?, max? := furthest (·.max?) max usual.max? }

end Base

/-- The height of the point from which a glyph is placed in vertical text (`vorg#`, `vorg#vertical-origin-table-format`): that of `VORG` in a font with `CFF ` or `CFF2`, where the glyph has
one or else the default; and in all others the top of the glyph and its bearing there. A font with TrueType outlines does not use the
table (`vorg#/3`). -/
def verticalOrigin (hasTrueType : Bool) (vorg? : Option (Int × List (Nat × Int))) (glyph : Nat) (yMax topSideBearing : Rat) : Rat :=
  match hasTrueType, vorg? with
  | false, some (default, own) => ((own.find? (·.1 = glyph)).map (·.2)).getD default
  | _, _ => yMax + topSideBearing

/-- `BASE` for text in one direction (`base#base-table-organization`, `base#text-direction`, `base#axis-table`), with the variations that its
values have.
[`base#base-header/8,9`, `base#base-table-and-opentype-font-variations/13`, `base#base-table-organization/3,5`, `chapter2#device-and-variationindex-tables/17`,
`chapter2#opentype-layout-and-font-variations/8`] -/
def Font.baseAxis? (f : Font) (isVertical : Bool) : Read (Option (Base.Axis × Option ItemVariations)) := do
  let some (b, h) ← f.known? (.of "BASE") Base.Header.read | return none
  let some axis ← (if isVertical then h.vertAxisOffset else h.horizAxisOffset).get? | return none
  let variations? ← match h.itemVarStoreOffset with
    | some l => f.store? b l.offset
    | none => pure none
  return some (axis, variations?)

/-! ## Justification -/

namespace Jstf

/-- What one suggestion turns on and off, and how far glyphs can be moved (`jstf#justification-priority-table`,
`jstf#justification-modification-list-table`, `jstf#justification-maximum-table`). -/
structure Suggestion where
  gsubOn : List Nat := []
  gsubOff : List Nat := []
  gposOn : List Nat := []
  gposOff : List Nat := []
  most : List Lookup := []
deriving Inhabited

def lookupsOf (l : Link JstfModList) : Read (List Nat) := do
  let some list ← l.get? | return []
  return (← list.lookupIndices.toArray).toList

def mostOf (l : Link JstfMax) : Read (List Lookup) := do
  let some list ← l.get? | return []
  (← list.lookupOffsets.toArray).toList.mapM (·.get)

/-- What a priority says to make a line longer, or shorter. -/
def JstfPriority.suggestion (p : JstfPriority) (isLonger : Bool) : Read Suggestion := do
  if isLonger then return {
    gsubOn := ← lookupsOf p.gsubExtensionEnableOffset, gsubOff := ← lookupsOf p.gsubExtensionDisableOffset
    gposOn := ← lookupsOf p.gposExtensionEnableOffset, gposOff := ← lookupsOf p.gposExtensionDisableOffset
    most := ← mostOf p.extensionJstfMaxOffset }
  else return {
    gsubOn := ← lookupsOf p.gsubShrinkageEnableOffset, gsubOff := ← lookupsOf p.gsubShrinkageDisableOffset
    gposOn := ← lookupsOf p.gposShrinkageEnableOffset, gposOff := ← lookupsOf p.gposShrinkageDisableOffset
    most := ← mostOf p.shrinkageJstfMaxOffset }

/-- The suggestions for a language, in the order of their priorities (`jstf#jstf-header`, `jstf#jstf-header/3`, `jstf#justification-script-table`,
`jstf#justification-script-table/4`, `jstf#justification-language-system-table`), and the glyphs that make a line longer when they are put
between others (`jstf#extender-glyph-table`). A script that the table does not have has none. -/
def Header.suggestions (h : Header) (scripts languages : List Tag) (isLonger : Bool) : Read (List Suggestion × List Nat) := do
  let records := (← h.jstfScriptRecords.toArray).toList
  let some r := scripts.findSome? fun tag => records.find? (·.jstfScriptTag = tag) | return ([], [])
  let some script ← r.jstfScriptOffset.get? | return ([], [])
  let own := (← script.jstfLangSysRecords.toArray).toList
  let some language ← (match languages.findSome? fun tag => own.find? (·.jstfLangSysTag = tag) with
    | some r => r.jstfLangSysOffset.get?
    | none => script.defJstfLangSysOffset.get?) | return ([], [])
  let extenders ← match ← script.extenderGlyphOffset.get? with
    | some t => pure (← t.extenderGlyphs.toArray).toList
    | none => pure []
  return (← (← language.jstfPriorityOffsets.toArray).toList.mapM fun l => do (← l.get).suggestion isLonger, extenders)

/-- The lookups of a text after a suggestion: those that it had, without the ones that are turned off, and with the ones that are turned on.
They are those that were really applied, also where an instance has others (`jstf#jstf-table-organization/22`). -/
def changed (applied on off : List Nat) : List Nat := (applied.filter (!off.contains ·)) ++ on.filter (!applied.contains ·) |>.mergeSort (· ≤ ·)

/-- How a line is justified (`jstf#jstf-table-organization`, `jstf#justification-language-system-table/2`): the suggestions one after the other from
the one with priority 0 on, each applied to the text without any of the others (`jstf#jstf-table-organization/18`,
`jstf#justification-modification-list-table/7`), up to the first with which the line has a length that is good enough. If there is none, the
last one stands. `lay` lays the text out with some lookups of `GSUB` and `GPOS`, and `isGood` says whether its length is right. -/
def justify {α : Type} (lay : (gsub gpos : List Nat) → List Lookup → Read α) (isGood : α → Bool) (gsub gpos : List Nat) :
    List Suggestion → (last? : Option α) → Read (Option α)
  | [], last? => return last?
  | s :: rest, _ => do
    let now ← lay (changed gsub s.gsubOn s.gsubOff) (changed gpos s.gposOn s.gposOff) s.most
    if isGood now then return some now else justify lay isGood gsub gpos rest (some now)

/-- By how much one place of a line is moved when it lacks some width: a part of the most that each of the glyphs allows, the same part for
all of them (`jstf#justification-maximum-table`). Nothing if all together do not allow enough. -/
def share (most : List Rat) (lacking : Rat) : Option (List Rat) :=
  let total := most.foldl (· + ·) 0
  if lacking = 0 then some (most.map fun _ => 0)
  else if total = 0 ∨ lacking / total < 0 ∨ lacking / total > 1 then none
  else some (most.map (· * (lacking / total)))

end Jstf

end Fonts
