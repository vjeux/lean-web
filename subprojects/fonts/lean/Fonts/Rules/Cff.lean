import Fonts.Cff.Charstring
import Fonts.Rules.Tables
import Fonts.Gen.Numbers
import Raster.Curve

/-!
# Rules for `CFF2` and `CFF `

What the page `cff2` and Adobe's notes ask of a font: alignment zones and stems first (`cff2#hints`, `cff2#privatedict-hinting-operators`), by which no outline changes, and then the rules.
-/

namespace Fonts.Cff

/-! ## Zones and widths -/

/-- A zone that features of glyphs are aligned to: from its lower to its upper end. The flat one is the upper end of a zone at the bottom of glyphs, and
the lower one of a zone at the top. -/
structure AlignmentZone where
  low : Rat
  high : Rat
  isBottom : Bool
deriving Repr, DecidableEq, Inhabited

def AlignmentZone.flat (z : AlignmentZone) : Rat := if z.isBottom then z.high else z.low

private def pairs : List Rat → List (Rat × Rat)
  | a :: b :: rest => (a, b) :: pairs rest
  | _ => []

/-- The zones of a Private DICT: the first pair of `BlueValues` and all of `OtherBlues` are at the bottom, and the others at the top.
[`cff2#privatedict-hinting-operators/3,5,6,8-11,28,30-32,34-36`] -/
def zones (blueValues otherBlues : List Rat) : List AlignmentZone :=
  (match pairs blueValues with
    | [] => []
    | (a, b) :: rest => { low := a, high := b, isBottom := true } :: rest.map fun (a, b) => { low := a, high := b, isBottom := false }) ++
  (pairs otherBlues).map fun (a, b) => { low := a, high := b, isBottom := true }

/-! ## Stems of a glyph (`cff2#hints/38`) -/

/-- A stem, or an edge without one, which a width of -20 or -21 says: the first is the upper or right edge of what is below it, the second a lower or left
one. -/
inductive StemHint where
  | stem (low high : Rat)
  | edge (at_ : Rat) (isHigh : Bool)
deriving Repr, DecidableEq, Inhabited

/-- [`cff2#hints/41,42,45,46`] -/
def StemHint.of (low high : Rat) : StemHint :=
  if high - low = -20 then .edge low true else if high - low = -21 then .edge high false else .stem low high

/-- Where a stem is in the order of all, by its lower or left edge; an edge alone is where it is itself, and not where its first number says (`cff2#hints`).
[`cff2#hints/49,50`] -/
def StemHint.place : StemHint → Rat
  | .stem low _ => low
  | .edge at_ _ => at_

/-- Whether two stems are over each other, which an edge alone never is (`cff2#hints`).
[`cff2#hints/48`] -/
def StemHint.overlaps : StemHint → StemHint → Bool
  | .stem a b, .stem c d => a < d && c < b
  | _, _ => false

def anyTwo {α : Type} (f : α → α → Bool) : List α → Bool
  | [] => false
  | a :: rest => rest.any (f a) || anyTwo f rest

/-- The stems of one direction. -/
def stemsOf (steps : Array Step) (isHorizontal : Bool) : List StemHint := steps.toList.filterMap fun
  | .hstem low high => if isHorizontal then some (.of low high) else none
  | .vstem low high => if isHorizontal then none else some (.of low high)
  | _ => none

/-- Whether two of some stems are over each other, for those that a mask has; without one all of them count. -/
def overlapWithin (steps : Array Step) (mask? : Option (List Bool)) : Bool :=
  let (h, v) := (stemsOf steps true, stemsOf steps false)
  let pick (all : List StemHint) (from_ : Nat) := match mask? with
    | some m => (all.zipIdx.filter fun (_, k) => m[from_ + k]?.getD false).map (·.1)
    | none => all
  anyTwo StemHint.overlaps (pick h 0) || anyTwo StemHint.overlaps (pick v h.length)

/-- Whether two stems that count at the same time are over each other. Before the first mask all of them count: a glyph whose stems are over each other has one before it draws anything
(`cff2#charstring-hint-operators/21`; #5177 §4.3). Counters can stand between the stems and that mask (#5177 §3.1). -/
def hasOverlap (steps : Array Step) : Bool :=
  let masks := steps.toList.filterMap fun
    | .hintmask active => some active.toList
    | _ => none
  let isLate := match steps.toList.find? fun s => !(s matches .hstem .. | .vstem .. | .cntrmask _) with
    | some (.hintmask _) => false
    | _ => true
  (isLate && overlapWithin steps none) || masks.any fun m => overlapWithin steps (some m)

/-- Whether two stems that have a counter between them are over each other (`cff2#charstring-hint-operators/66`). -/
def hasCounterOverlap (steps : Array Step) : Bool := steps.any fun
  | .cntrmask stems => overlapWithin steps (some stems.toList)
  | _ => false

/-- Each flex by its length and its depth (#5177 §2.2 and §4.1): how far apart its ends are in the direction in which it goes, and how far the point where its two curves join is from the line
between them. `here` is where the pen is. -/
def flexesOf : (here : Rat × Rat) → List Step → List (Rat × Rat)
  | here, .flex _ :: .curveTo _ _ _ _ jx jy :: .curveTo _ _ cx cy x y :: rest =>
    let isHorizontal := (cx - here.1).abs > (cy - here.2).abs
    (if isHorizontal then ((x - here.1).abs, (jy - y).abs) else ((y - here.2).abs, (jx - x).abs)) :: flexesOf (x, y) rest
  | _, .moveTo x y :: rest => flexesOf (x, y) rest
  | _, .lineTo x y :: rest => flexesOf (x, y) rest
  | _, .curveTo _ _ _ _ x y :: rest => flexesOf (x, y) rest
  | here, _ :: rest => flexesOf here rest
  | _, [] => []

/-- Whether the name of a font comes before another one: by its bytes, and before all that it is the beginning of (#5176 §7). -/
def isBefore : List Nat → List Nat → Bool
  | [], _ :: _ => true
  | a :: as, b :: bs => a < b || (a = b && isBefore as bs)
  | _, [] => false

end Fonts.Cff

namespace Fonts.Rules

open Cff

private def cff2? (f : Font) : Read (Option Cff.Table) := if has f "CFF2" then f.cff? else return none

/-- A rule about each Private DICT. -/
private def everyPrivate (source : String) (holds : Dict → Read Bool) (strength : Strength := .must) : Rule :=
  .about cff2? source (fun _ t => do
    let n := (t.dicts?.map (·.count)).getD 1
    (List.range n).allM fun k => do holds (← t.fontDict k).privateDict) strength

/-- A rule about each glyph. -/
private def everyGlyph (source : String) (holds : Cff.Table → Nat → Read Bool) (strength : Strength := .must) : Rule :=
  .about cff2? source (fun _ t => (List.range t.charStrings.count).allM (holds t)) strength

private def steps (t : Cff.Table) (glyph : Nat) : Read (Array Step) := return (← glyphSteps t glyph mostOperators).parts[0]?.getD #[]

/-- Whether offsets have no more bytes than the last one of them needs (`cff2#index-data/21,22`). -/
private def isSmallest (i : Index) : Read Bool := do
  -- an empty one has no offsets that could be read
  if i.count = 0 ∨ i.offsetSize = 1 then return true
  return (← Index.readOffset i.bytes i.offsetSize (i.offsets + i.count * i.offsetSize)) ≥ 0x100 ^ (i.offsetSize - 1)

/-- The coordinates on each axis between which every scalar of some regions is on a line: their ends and peaks, those of the axis, and beside a peak that is an end the place where the region is not. -/
def corners (regions : List (List RegionAxisCoordinates)) (axis : Nat) : List Int :=
  let of (r : RegionAxisCoordinates) : List Int := [r.startCoord, r.peakCoord, r.endCoord] ++
    (if r.startCoord = r.peakCoord then [r.startCoord - 1] else []) ++ (if r.endCoord = r.peakCoord then [r.endCoord + 1] else [])
  (([-0x4000, 0, 0x4000] ++ (regions.filterMap (·[axis]?)).flatMap of).filter fun c => -0x4000 ≤ c && c ≤ 0x4000).eraseDups

/-- Instances of `CFF2` among which the largest and the smallest value of everything that is blended are, and of each difference of two such values: a blended value is a sum of products of one factor for
each axis, so between corners it has none. There can be so many that nobody waits for them. -/
def cornerInstances (t : Cff.Table) : Read (List (Array Int)) := do
  let some v := t.variations? | return [#[]]
  let regions ← (← list v.regions.variationRegions).mapM fun r => list r.regionAxes
  let axes := (List.range v.regions.axisCount).map (corners regions)
  if (axes.map (·.length)).foldl (· * ·) 1 > 4096 then .error (.limit "instances at which a font is looked at")
  return axes.foldl (init := [#[]]) fun all own => all.flatMap fun c => own.map c.push

/-- A rule about each Private DICT at every instance. -/
private def everyInstance (source : String) (holds : Dict → Bool) : Rule :=
  .about cff2? source fun f t => do
    (← cornerInstances t).allM fun instance_ => do
      let some t ← f.cff? instance_ | return true
      (List.range ((t.dicts?.map (·.count)).getD 1)).allM fun k => return holds (← t.fontDict k).privateDict

private def zonesOf (d : Dict) : List AlignmentZone := zones (d.deltas PrivateDict2.BlueValues).toList (d.deltas PrivateDict2.OtherBlues).toList

/-- Whether the first number of each pair is not above the second one. -/
private def areUpright (values : Array Rat) : Bool := (List.range (values.size / 2)).all fun k => values[2 * k]! ≤ values[2 * k + 1]!

private def areApart (all : List AlignmentZone) (far : Rat) : Bool := isChain (fun a b => b.low - a.high ≥ far) (all.mergeSort fun a b => a.low ≤ b.low)

/-- What `CFF2` asks of a font.
[`cff2#blended-stem-and-edge-hints/9,10`, `cff2#charstring-hint-operators/41,43`, `cff2#fvar-table/1`, `cff2#head-table/5`, `cff2#hints/12,19`, `cff2#index-data/22`,
`cff2#privatedict-hinting-operators/131,137`, `cff2#topdict-operator-specifications/8,25,28`] -/
def ofCff2 : List Rule := [
  .about cff2? "cff2#organization-of-the-cff2-table/28" fun f t => return t.variations?.isNone || isVariable f,
  .about cff2? "cff2#index-data/21" (fun _ t => do
    let own ← (List.range ((t.dicts?.map (·.count)).getD 0)).mapM fun k => return (← t.fontDict k).subrs
    ([t.charStrings, t.globalSubrs] ++ t.dicts?.toList ++ own).allM isSmallest) .should,
  .about cff2? "cff2#topdict-operator-specifications/15" fun _ t => return (t.dicts?.map (·.count)) ≠ some 1 || (t.top.get? TopDict2.FontDICTSelectOffset).isNone,
  .about cff2? "cff2#topdict-operator-specifications/23" fun _ t => return (t.top.get? TopDict2.FontMatrix).all fun m => m[0]? = m[3]?,
  .about cff2? "cff2#topdict-operator-specifications/26" (fun f t => return (← f.head).unitsPerEm ≠ 1000 || (t.top.get? TopDict2.FontMatrix).isNone) .should,
  .about cff2? "cff2#privatedict-subroutine-operator/5" fun _ t => (List.range ((t.dicts?.map (·.count)).getD 0)).allM fun k => do
    -- the Private DICT alone, for the subroutines cannot be read at an offset of 0, and then whether there are any
    let some dicts := t.dicts? | return true
    let font ← Dict.read true (← dicts.get k) none t.mostBits
    let some [size, offset] ← font.naturals? TopDict.Private | return true
    let own ← Dict.read true (← t.bytes.sub offset size) (some fun _ => .ok #[]) t.mostBits
    match ← own.natural? PrivateDict2.LocalSubrINDEXOffset with
    | none => return true
    | some 0 => return false
    | some o => return (← Index.read true t.bytes (offset + o)).1.count ≠ 0,
  everyPrivate "cff2#privatedict-hinting-operators/7" fun d => return areUpright (d.deltas PrivateDict2.BlueValues),
  everyInstance "cff2#privatedict-hinting-operators/8" fun d => areUpright (d.deltas PrivateDict2.BlueValues),
  everyInstance "cff2#privatedict-hinting-operators/35" fun d => areUpright (d.deltas PrivateDict2.OtherBlues),
  everyPrivate "cff2#privatedict-hinting-operators/13" fun d => return (d.deltas PrivateDict2.BlueValues).size ≤ 14,
  everyPrivate "cff2#privatedict-hinting-operators/14" fun d => return areApart (zonesOf d) (2 * (((d.get? PrivateDict2.BlueFuzz).bind (·[0]?)).getD 1) + 1),
  everyPrivate "cff2#privatedict-hinting-operators/129" fun d => return ([PrivateDict2.StdHW, PrivateDict2.StdVW].filterMap d.get?).all fun v => v.all (· ≥ 0),
  everyPrivate "cff2#privatedict-hinting-operators/135" fun d => return [PrivateDict2.StemSnapH, PrivateDict2.StemSnapV].all fun o => isChain (· < ·) (d.deltas o).toList,
  everyPrivate "cff2#privatedict-hinting-operators/106" (fun d => return (d.get? PrivateDict2.BlueFuzz).any fun v => v[0]? = some 0) .should,
  everyGlyph "cff2#hints/24" fun t g => do
    let s ← steps t g
    return [true, false].all fun h => isChain (fun a b => a.place ≤ b.place) (stemsOf s h),
  everyGlyph "cff2#charstring-hint-operators/8" fun t g => do
    -- a stem of an operator without masks is over no other one, and there is no mask
    let all ← glyphSteps t g mostOperators
    let isPlain (operator : Nat) : Bool := [CharString.hstem, CharString.vstem].contains operator
    if !all.stemOperators.any isPlain then return true
    let steps := all.parts[0]?.getD #[]
    let (h, v) := (stemsOf steps true, stemsOf steps false)
    let isOver (stems : List StemHint) (operators : List Nat) : Bool := anyTwo (fun (a, x) (b, y) => (isPlain x || isPlain y) && a.overlaps b) (stems.zip operators)
    return !isOver h all.stemOperators && !isOver v (all.stemOperators.drop h.length) && !steps.any (· matches .hintmask _),
  everyGlyph "cff2#charstring-hint-operators/21" fun t g => return !hasOverlap (← steps t g),
  everyGlyph "cff2#charstring-hint-operators/66" fun t g => return !hasCounterOverlap (← steps t g),
  .about (fun f => return if has f "CFF2" then some () else none) "cff2#sfnt-header/1" fun f _ => return f.sfntVersion = 0x4F54544F,
  .about (fun f => if has f "CFF2" then some <$> f.maxp else return none) "cff2#maxp-table/2" fun _ (b, _) => return b.version = 0x5000,
  .about cff2? "cff2#head-table/3" fun f t => do
    let some m := t.top.get? TopDict2.FontMatrix | return (← f.head).unitsPerEm = 1000
    return m[0]? = some (1 / ((← f.head).unitsPerEm : Rat)),
  .about cff2? "cff2#fvar-table/2" fun f t => return t.variations?.isNone || has f "fvar"]

/-! ## `CFF ` -/

private def fontSet? (f : Font) : Read (Option FontSet) := do
  let some (b, _) ← f.known? (.of "CFF ") Table.headerSize | return none
  some <$> FontSet.read b

private def cff1? (f : Font) : Read (Option Cff.Table) := if has f "CFF " && !has f "CFF2" then f.cff? else return none

/-- A rule about the names of the fonts in a set, but for those that were taken out. -/
private def ofFontNames (source : String) (holds : List (List Nat) → Bool) (strength : Strength := .must) : Rule :=
  .about fontSet? source (fun _ s => return holds (← (List.range s.names.count).filterMapM s.name?)) strength

/-- A rule about each Font DICT with its Private DICT; in a font without CIDs the Top DICT is the only one. -/
private def everyFontDict (source : String) (holds : FontDict → Bool) : Rule :=
  .about cff1? source fun _ t => (List.range ((t.dicts?.map (·.count)).getD 1)).allM fun k => return holds (← t.fontDict k)

/-- A rule about what each charstring does. -/
private def everyCharstring (source : String) (holds : GlyphSteps → Bool) : Rule :=
  .about cff1? source fun _ t => (List.range t.charStrings.count).allM fun glyph => return holds (← glyphSteps t glyph mostOperators)

/-- Whether an operator of a DICT stands behind another one, if it is there. -/
private def isBehind (d : Dict) (late early : Nat) : Bool := ((d.takeWhile (·.1 ≠ late)).any (·.1 = early)) || (d.get? late).isNone

/-- Whether a DICT begins with an operator, if it has it. -/
private def isFirst (d : Dict) (operator : Nat) : Bool := (d.get? operator).isNone || d.head?.any (·.1 = operator)

private def allStems (g : GlyphSteps) : List StemHint := g.parts.toList.flatMap fun s => stemsOf s true ++ stemsOf s false

private def hasMask (g : GlyphSteps) : Bool := g.parts.any fun s => s.any (· matches .hintmask _)

/-- Whether the first offset of an INDEX is 1, so that its first object begins behind the offsets. -/
private def beginsAtOne (i : Index) : Read Bool := do
  if i.count = 0 then return true
  return (← Index.readOffset i.bytes i.offsetSize i.offsets) = 1

/-- Points that a glyph has on its outline, in the units of its charstring: the ends of its lines, and some of each curve, which is halved five times. -/
def pointsOn (g : GlyphSteps) : List (Rat × Rat) := g.parts.toList.flatMap fun steps => Id.run do
  let mut here : Rat × Rat := (0, 0)
  let mut all : List (Rat × Rat) := []
  for s in steps do
    match s with
    | .moveTo x y => here := (x, y)
    | .lineTo x y =>
      all := here :: (x, y) :: all
      here := (x, y)
    | .curveTo x1 y1 x2 y2 x3 y3 =>
      let c : Raster.Cubic := ⟨⟨here.1, here.2⟩, ⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩
      all := here :: (c.parts 5).map (fun p => (p.p₃.x, p.p₃.y)) ++ all
      here := (x3, y3)
    | _ => pure ()
  return all

/-- What Adobe's notes ask of whoever makes a font `CFF `. A rule has the number of its note, the section, and the sentence there; `plrm` is the PostScript manual. -/
def ofCff : List Rule := [
  .about cff1? "plrm#5.2.1:35" fun _ t => do
    -- in a font with CIDs each glyph can have units of its own
    let some (left, bottom, right, top) ← t.box? | return true
    if t.isCid then return true
    (List.range t.charStrings.count).allM fun glyph =>
      return (pointsOn (← glyphSteps t glyph mostOperators)).all fun (x, y) => left ≤ x && x ≤ right && bottom ≤ y && y ≤ top,
  .about fontSet? "5176#5:16" fun f s => do
    let own ← match ← cff1? f with
      | none => pure []
      | some t => pure (t.charStrings :: (t.dicts?.toList ++ (← (List.range ((t.dicts?.map (·.count)).getD 1)).mapM fun k => return (← t.fontDict k).subrs)))
    ([s.names, s.tops, s.strings, s.globalSubrs] ++ own).allM beginsAtOne,
  ofFontNames "5176#7:2" (isChain isBefore ·),
  ofFontNames "5176#7:6" (fun names => names.all fun name => name.length ≤ 127 &&
    !name.any (("[](){}<>/%".toList.map Char.toNat ++ [0, 9, 10, 12, 13, 32]).contains ·)) .should,
  ofFontNames "5176#7:7" (fun names => names.all fun name => name.all fun c => 33 ≤ c && c ≤ 126) .should,
  .about fontSet? "5176#17:9" fun _ s => (List.range s.tops.count).allM fun k =>
    return isFirst (← Dict.read false (← s.tops.get k) none s.mostBits) TopDict.SyntheticBase,
  .about cff1? "5176#18:5" fun _ t => return isFirst t.top TopDict.ROS,
  .about cff1? "5176#10:2" fun _ t => do
    let all ← (List.range t.strings.count).mapM fun k => t.string (standardStrings.size + k)
    return isChain (· ≠ ·) (all.mergeSort fun a b => a ≤ b),
  .about cff1? "5176#10:10" fun _ t => do
    if t.isCid then return true
    return (← t.charset).all (· ≤ 64999),
  .about cff1? "5176#11:3" fun _ t => return isChain (· < ·) ((← t.charset).toList.mergeSort (· ≤ ·)),
  .about cff1? "5176#11:6" fun _ t => return t.charStrings.count > 0,
  .about cff1? "5176#12:2" fun _ t => return (t.top.filter (·.1 = TopDict.Encoding)).length ≤ (if t.isCid then 0 else 1),
  .about cff1? "5176#F:1" fun _ t => return (t.top.filter (·.1 = TopDict.PostScript)).length ≤ 1,
  everyFontDict "5176#F:2" fun d => (d.privateDict.get? TopDict.PostScript).isNone,
  everyFontDict "5176#15:27" fun d =>
    isBehind d.privateDict PrivateDict.OtherBlues PrivateDict.BlueValues && isBehind d.privateDict PrivateDict.FamilyOtherBlues PrivateDict.FamilyBlues,
  everyFontDict "5176#15:28" fun d => (d.dict.get? TopDict.Private).isSome,
  everyCharstring "5177#2.1:9" fun g => (allStems g).all fun
    | .stem low high => low ≤ high
    | .edge .. => true,
  everyCharstring "5177#2.2:9" fun g => g.parts.all fun s => (flexesOf (0, 0) s.toList).all fun (length, depth) => depth < length,
  -- the operators for stems in the order in which the text has them
  everyCharstring "5177#3.1:13" fun g =>
    isChain (· ≤ ·) (g.stemOperators.map ([CharString.hstem, CharString.hstemhm, CharString.vstem, CharString.vstemhm].idxOf ·)),
  .about cff1? "5177#4.2:5" (fun _ t => (List.range t.charStrings.count).allM fun glyph => do
    -- a width that is the default is not said
    let own := (← t.font glyph).privateDict
    return (← glyphSteps t glyph mostOperators).width?.all fun more =>
      some (more + ((own.value privateDefaults PrivateDict.nominalWidthX)[0]?.getD 0)) ≠ (own.value privateDefaults PrivateDict.defaultWidthX)[0]?) .should,
  everyCharstring "5177#4.3:5" fun g => g.parts.all fun s => [true, false].all fun h => isChain (fun a b => a.place ≤ b.place) (stemsOf s h),
  everyCharstring "5177#4.3:18" fun g => g.parts.all fun s => !hasOverlap s,
  everyCharstring "5177#4.3:37" fun g => !hasMask g || !g.stemOperators.any ([CharString.hstem, CharString.vstem].contains ·),
  everyCharstring "5177#4.3:50" fun g => !g.hasStrayBits]

end Fonts.Rules
