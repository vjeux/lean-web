import Fonts.Layout.Substitute
import Fonts.Gen.Gpos

/-!
# `GPOS`: where glyphs are put

What each lookup of `GPOS` does with the glyphs of a text (the page `gpos` of the OpenType specification), in font units and exactly. A glyph
stands at the pen, moved by its placement, and moves the pen on by its advance (`gpos#overview`). Changes add up from lookup to lookup, and a
glyph that is attached to another one goes where that one is (`gpos#gpos-table-organization`).
-/

namespace Fonts.Layout

open Common Gpos

/-- The way in which a line goes. -/
inductive Direction where
  | leftToRight | rightToLeft | topToBottom | bottomToTop
deriving DecidableEq, Repr, Inhabited

def Direction.isHorizontal (d : Direction) : Bool := d = .leftToRight ∨ d = .rightToLeft
/-- Whether the pen goes towards smaller coordinates: to the left, or down.
[`gpos#overview/31-33`] -/
def Direction.isBackward (d : Direction) : Bool := d = .rightToLeft ∨ d = .topToBottom
/-- Whether the text ends where the line begins: at the left, or at the top. -/
def Direction.isReversed (d : Direction) : Bool := d = .rightToLeft ∨ d = .bottomToTop

/-- Where a glyph is put.
[`gpos#overview/13,28,29`] -/
structure Spot where
  xPlacement : Rat := 0
  yPlacement : Rat := 0
  /-- How far the pen goes on. In vertical text it is a height, above 0 for a line that goes down. -/
  xAdvance : Rat := 0
  yAdvance : Rat := 0
  /-- The glyph that it is attached to. A mark follows it in both directions, and a glyph that is joined to another one only across the
  line. -/
  on? : Option Nat := none
  isJoined : Bool := false
  /-- For a mark whose engine takes only what stood there when it was attached (`Setting.attachesAtOnce`): how far across the line its base had been moved by then. -/
  across? : Option Rat := none
deriving Repr, DecidableEq, Inhabited

/-- What values depend on besides the font: the instance, the size, and what a place on an outline is at that size. -/
structure Setting where
  definitions : Definitions := {}
  direction : Direction := .leftToRight
  instance_ : Array Int := #[]
  unitsPerEm : Nat := 1000
  /-- The size in pixels per em, for corrections that a font has for single sizes. -/
  xPpem? : Option Nat := none
  yPpem? : Option Nat := none
  /-- Whether both of two joined glyphs end at the joint: the first one at its exit, and the second one begins at its entry. By the page the advance of the first one alone changes, and all glyphs have the same
  places either way. -/
  cutsAtJoints : Bool := false
  /-- Whether a mark follows its base only along the line, and across it goes with what the base had been moved by when the mark was attached. By the page a mark is put on an anchor of its base, wherever that
  is in the end (`gpos#lookup-type-4-subtable-mark-to-base-attachment-positioning`). -/
  attachesAtOnce : Bool := false
  /-- Whether a cursive lookup at a glyph joins it with the one before it. The page joins a glyph with "the following glyph" (`gpos#lookup-type-3-subtable-cursive-attachment-positioning`), and either way a whole
  line comes out the same; but a context names the one glyph at which the lookup is applied. -/
  joinsBackwards : Bool := false
  /-- A point of the outline of a glyph at this size, in font units. -/
  pointOf : (glyph point : Nat) → Read (Option (Rat × Rat)) := fun _ _ => return none

/-- A correction for a size, in font units, or what a value changes by in the instance (`chapter2#device-and-variationindex-tables/6`,
`gpos#gpos-table-and-opentype-font-variations/6`).
[`base#base-table-and-opentype-font-variations/24`, `base#itemvariationstore-table/4`, `chapter2#device-and-variationindex-tables/1`, `chapter2#opentype-layout-and-font-variations/6,7`,
`gdef#item-variation-store-table/4`, `gdef#ligature-caret-list-table/27`, `gdef#overview/37,65`, `gpos#anchor-table/22,25`, `gpos#gpos-table-and-opentype-font-variations/8,9,20,24`,
`jstf#jstf-table-and-opentype-font-variations/15,16`, `ttochap1#opentype-layout-and-font-variations/6`] -/
def Setting.correction (s : Setting) (ppem? : Option Nat) (l : Link DeviceTable) : Read Rat := do
  match ← l.get? with
  | none => return 0
  | some (.device t) => match ppem? with
    | some ppem => do
      let pixels ← t.delta ppem
      return if ppem = 0 then 0 else (pixels : Rat) * s.unitsPerEm / ppem
    | none => return 0
  | some (.variationIndex t) => match s.definitions.variations? with
    | some v =>
      if t.deltaSetOuterIndex = 0xFFFF ∧ t.deltaSetInnerIndex = 0xFFFF then return 0
      v.delta t.deltaSetOuterIndex t.deltaSetInnerIndex s.instance_
    | none => return 0

/-- What a value record adds to where a glyph is. Every field can be missing, by the flags that say which ones are there
(`gpos#value-record/5,10`), and an advance counts only along its own axis. So `kern` moves a glyph without the pen, across the line, too, and changes the advance by other numbers for single sizes
(`script-standard#kerning/4`, `script-thaana#kerning/4`, `script-lao#kerning/4`).
[`features_ae#tag-apkn/10`, `features_ae#tag-cpsp/15`, `features_ae#tag-dist/13`, `features_uz#tag-vapk/9`, `gpos#example-2-singleposformat1-subtable/3`, `gpos#gpos-table-organization/34`,
`gpos#lookup-type-2-subtable-pair-adjustment-positioning/3`, `gpos#overview/26,34,35`, `gpos#value-record/2-4,15`, `script-arabic#kerning/2,4`, `script-hebrew#kerning/2,4`,
`script-syriac#kerning/2,4`, `script-thai#kerning/2,4`] -/
def Setting.adjust (s : Setting) (p : Spot) (r : ValueRecord) : Read Spot := do
  let of (value : Option Int) (device : Option (Link DeviceTable)) (ppem? : Option Nat) : Read Rat := do
    return ((value.getD 0 : Int) : Rat) + (← (device.mapM (s.correction ppem?))).getD 0
  let p := { p with xPlacement := p.xPlacement + (← of r.xPlacement r.xPlaDeviceOffset s.xPpem?)
                    yPlacement := p.yPlacement + (← of r.yPlacement r.yPlaDeviceOffset s.yPpem?) }
  if s.direction.isHorizontal then return { p with xAdvance := p.xAdvance + (← of r.xAdvance r.xAdvDeviceOffset s.xPpem?) }
  else return { p with yAdvance := p.yAdvance + (← of r.yAdvance r.yAdvDeviceOffset s.yPpem?) }

/-- Where an anchor is (`gpos#anchor-table`): its coordinates, or with a point of the outline where that is after hinting, or with
corrections.
[`gpos#anchor-table/3-5,12,14,18-20,24`, `gpos#example-16-anchorformat2-table/2`, `gpos#example-17-anchorformat3-table/2`] -/
def Setting.anchor (s : Setting) (glyph : Nat) : Anchor → Read (Rat × Rat)
  | .format1 a => return (a.xCoordinate, a.yCoordinate)
  | .format2 a => return (← s.pointOf glyph a.anchorPoint).getD (a.xCoordinate, a.yCoordinate)
  | .format3 a => return (a.xCoordinate + (← s.correction s.xPpem? a.xDeviceOffset), a.yCoordinate + (← s.correction s.yPpem? a.yDeviceOffset))

/-- The record of one glyph in `SinglePos` (`gpos#lookup-type-1-subtable-single-adjustment-positioning`): the same for all, or one for each.
[`gpos#lookup-type-1-subtable-single-adjustment-positioning/1,3,5,8,12,25`] -/
def singleValue (glyph : Nat) : SinglePos → Read (Option ValueRecord)
  | .format1 t => do return (coverageIndex (← (← t.coverageOffset.get).ranges) glyph).map fun _ => t.valueRecord
  | .format2 t => do
    let some k := coverageIndex (← (← t.coverageOffset.get).ranges) glyph | return none
    if k < t.valueCount then some <$> t.valueRecords.get k else return none

/-- The records of a pair, and whether the second glyph has one: if not, it is the next glyph for the lookup
(`gpos#lookup-type-2-subtable-pair-adjustment-positioning/12,15`). By classes there is a record for each pair of them, class 0 included
(`gpos#lookup-type-2-subtable-pair-adjustment-positioning/53,57`), and the two tables of classes can be one
(`gpos#lookup-type-2-subtable-pair-adjustment-positioning/45`).
[`gpos#lookup-type-2-subtable-pair-adjustment-positioning/1,4,6,19,27,30,32,37,41,42,50,51,56`] -/
def pairValues (first second : Nat) : PairPos → Read (Option (ValueRecord × ValueRecord × Bool))
  | .format1 t => do
    let some k := coverageIndex (← (← t.coverageOffset.get).ranges) first | return none
    let some set ← t.pairSetOffsets.linked? k | return none
    let some p ← set.pairValueRecords.find? (·.secondGlyph = second) | return none
    return some (p.valueRecord1, p.valueRecord2, t.valueFormat2 ≠ 0)
  | .format2 t => do
    let some _ := coverageIndex (← (← t.coverageOffset.get).ranges) first | return none
    let one := classOf (← classes t.classDef1Offset) first
    let two := classOf (← classes t.classDef2Offset) second
    if one ≥ t.class1Count ∨ two ≥ t.class2Count then return none
    let p ← (← t.class1Records.get one).class2Records.get two
    return some (p.valueRecord1, p.valueRecord2, t.valueFormat2 ≠ 0)

/-- Where a glyph is joined to the one before it and to the one after it (`gpos#lookup-type-3-subtable-cursive-attachment-positioning`).
[`gpos#lookup-type-3-subtable-cursive-attachment-positioning/13`] -/
def joints (glyph : Nat) : CursivePos → Read (Option EntryExit)
  | .format1 t => do
    let some k := coverageIndex (← (← t.coverageOffset.get).ranges) glyph | return none
    if k < t.entryExitCount then some <$> t.entryExitRecords.get k else return none

/-- The class of a mark and its anchor. The record says the class, also when it is 0 (`gpos#mark-array-table/5`).
[`gpos#lookup-type-4-subtable-mark-to-base-attachment-positioning/3,12-14,20`, `gpos#lookup-type-5-subtable-mark-to-ligature-attachment-positioning/9,10,24`,
`gpos#lookup-type-6-subtable-mark-to-mark-attachment-positioning/4,5,19`, `gpos#mark-array-table/1,6`] -/
def markOf (coverage : Link Coverage) (marks : Link MarkArray) (glyph : Nat) : Read (Option (Nat × Anchor)) := do
  let some k := coverageIndex (← (← coverage.get).ranges) glyph | return none
  let marks ← marks.get
  if k ≥ marks.markCount then return none
  let r ← marks.markRecords.get k
  return some (r.markClass, ← r.markAnchorOffset.get)

/-- The places of glyphs while lookups go over them. The glyphs themselves do not change. -/
structure Page where
  items : Array Item
  spots : Array Spot
  work : Nat := 1000000
  /-- For an engine that remembers what a mark was on (`Manner.passesParts`): up to which place the lookup has looked for that, and what it came to, if to anything. -/
  found? : Option (Nat × Option Nat) := none
deriving Inhabited

def Page.change (p : Page) (k : Nat) (f : Spot → Read Spot) : Read Page := do
  let some s := p.spots[k]? | return p
  return { p with spots := p.spots.set! k (← f s) }

/-- Where a glyph is across the line by now, with all that it hangs on; a mark knows that since it was attached. -/
def acrossNow (isHorizontal : Bool) (spots : Array Spot) : (left k : Nat) → Rat
  | 0, _ => 0
  | left + 1, k => match spots[k]? with
    | none => 0
    | some q =>
      let own := if isHorizontal then q.yPlacement else q.xPlacement
      match q.on? with
      | none => own
      | some j => if q.isJoined then own + acrossNow isHorizontal spots left j else own + q.across?.getD 0

/-- Before a glyph is attached to another one: if that one hangs on it, by itself or by way of others, it is let go, and "keeps its initial position in the cross-stream direction relative to the baseline", as the last
glyph of a sequence does by a lookup with `RIGHT_TO_LEFT`, whatever a lookup before that did (`gpos#lookup-type-3-subtable-cursive-attachment-positioning`). So the lookup that comes last counts (`docs/open-points.md`), and no two
glyphs hang on each other. -/
def Page.freed (p : Page) (isHorizontal : Bool) (child parent : Nat) : Page :=
  let free (q : Spot) : Spot := { (if !q.isJoined then { q with xPlacement := 0, yPlacement := 0 } else if isHorizontal then { q with yPlacement := 0 } else { q with xPlacement := 0 }) with on? := none, isJoined := false }
  if hangs p.spots.size parent then { p with spots := p.spots.modify parent free } else p
where
  hangs : (left k : Nat) → Bool
    | 0, _ => false
    | left + 1, k => match (p.spots[k]?).bind (·.on?) with
      | none => false
      | some j => j = child || hangs left j

/-- A mark at the anchor of another glyph: of a letter or a ligature (`script-standard#mark-to-base-positioning/2`, `script-thaana#mark-to-base-positioning/2`, `script-lao#mark-to-base-positioning/2`), or of another mark
(`script-standard#mark-to-mark-positioning/2`, `script-lao#mark-to-mark-positioning/2`). Its own advance and what the other one has do not change. What is between the two pens is taken
away at the end (`Page.settle`).
[`gpos#anchor-table/1`, `gpos#gpos-table-organization/35`, `gpos#lookup-type-4-subtable-mark-to-base-attachment-positioning/1,5,6,27`,
`gpos#lookup-type-5-subtable-mark-to-ligature-attachment-positioning/1,17-19`, `gpos#lookup-type-6-subtable-mark-to-mark-attachment-positioning/11,12`, `gpos/GposLookupType enumeration/1`,
`script-arabic#mark-to-base-positioning/2`, `script-arabic#mark-to-mark-positioning/2`, `script-hebrew#mark-to-base-positioning/2`, `script-khmer#mark-to-mark-positioning/2`,
`script-syriac#mark-to-base-positioning/2`, `script-syriac#mark-to-mark-positioning/2`, `script-thai#mark-to-base-positioning/2`, `script-thai#mark-to-mark-positioning/2`] -/
def attach (s : Setting) (p : Page) (k other : Nat) (mark base : Anchor) : Read Page := do
  let (some x, some y) := (p.items[k]?, p.items[other]?) | return p
  let (mx, my) ← s.anchor x.glyph mark
  let (bx, by_) ← s.anchor y.glyph base
  let p := if s.attachesAtOnce then p else p.freed s.direction.isHorizontal k other
  let across? : Option Rat := if s.attachesAtOnce then some (acrossNow s.direction.isHorizontal p.spots p.spots.size other) else none
  p.change k fun q => return { q with xPlacement := bx - mx, yPlacement := by_ - my, on? := some other, isJoined := false, across? }

/-- For an engine that does so (`Setting.attachesAtOnce`): the glyphs that hang on each other from one on, turned round. What it hung on hangs on it now, and so on, each with the way between them in the other direction.
A glyph that is joined to two others in two lookups with different flags stands in the middle of such a chain. The chain ends before the glyph `stop`, which keeps what it hangs on. -/
def turnRound (isHorizontal : Bool) (spots : Array Spot) (child stop : Nat) : Array Spot := go spots.size spots child
where
  across (q : Spot) : Rat := if isHorizontal then q.yPlacement else q.xPlacement
  go : (left : Nat) → Array Spot → (child : Nat) → Array Spot
    | 0, spots, _ => spots
    | left + 1, spots, child => match spots[child]? with
      | some q => match q.on? with
        | some parent =>
          if !q.isJoined then spots
          else
            let spots := spots.modify child fun q => { q with on? := none, isJoined := false }
            if parent = stop then spots
            else
              let spots := go left spots parent
              -- in a circle this one has turned already
              let back := -(across (spots[child]?.getD q))
              spots.modify parent fun o => { (if isHorizontal then { o with yPlacement := back } else { o with xPlacement := back }) with on? := some child, isJoined := true, across? := none }
        | none => spots
      | none => spots

/-- Two glyphs joined at the exit of the first one and the entry of the second one. Along the line the advance of the first one changes "so that the anchors are aligned", and
across it one of them moves: the second one, or with `RIGHT_TO_LEFT` the first one
(`gpos#lookup-type-3-subtable-cursive-attachment-positioning`), so the last glyph of a chain stays on the baseline
(`chapter2#lookup-table`).
[`gpos#lookup-type-3-subtable-cursive-attachment-positioning/2,5-9,16`, `script-arabic#cursive-positioning/2`] -/
def connect (s : Setting) (p : Page) (i j : Nat) (isRightToLeft : Bool) (exit entry : Anchor) : Read Page := do
  let (some x, some y) := (p.items[i]?, p.items[j]?) | return p
  -- the one that moves hangs on the other one from now on, and that one not on it
  let (child, parent) := if isRightToLeft then (i, j) else (j, i)
  let p := if !s.attachesAtOnce then p.freed s.direction.isHorizontal child parent else
    let free (q : Spot) : Spot := if q.on? = some child then { (if s.direction.isHorizontal then { q with yPlacement := 0 } else { q with xPlacement := 0 }) with on? := none, isJoined := false, across? := none } else q
    let spots := if p.spots[child]?.any (·.on? = some parent) then p.spots else turnRound s.direction.isHorizontal p.spots child parent
    { p with spots := spots.modify parent free }
  let (some a, some b) := (p.spots[i]?, p.spots[j]?) | return p
  let (ex, ey) ← s.anchor x.glyph exit
  let (nx, ny) ← s.anchor y.glyph entry
  -- "so that the anchors are aligned" also over glyphs that the lookup passes over and that have a width
  let over (f : Spot → Rat) : Rat := if s.cutsAtJoints then 0 else ((p.spots.toList.take j).drop (i + 1)).foldl (fun sum q => sum + f q) 0
  let (overX, overY) := (over (·.xAdvance), over (·.yAdvance))
  let a := match s.direction with
    | .leftToRight => { a with xAdvance := ex + a.xPlacement - nx - b.xPlacement - overX }
    | .rightToLeft =>
      -- the glyph stays where it is, and its left edge moves
      let more := -(ex + a.xPlacement) - (b.xAdvance - nx - b.xPlacement) - overX
      { a with xAdvance := a.xAdvance + more, xPlacement := a.xPlacement + more }
    | .topToBottom => { a with yAdvance := ny + b.yPlacement - ey - a.yPlacement - overY }
    | .bottomToTop =>
      -- the same where a line goes up: the glyph moves, and its lower edge stays
      let more := ny + b.yPlacement + b.yAdvance - ey - a.yPlacement + overY
      { a with yAdvance := a.yAdvance - more, yPlacement := a.yPlacement + more }
  -- what is behind the joint in the first glyph, and before it in the second one
  let (a, b) := if !s.cutsAtJoints then (a, b) else match s.direction with
    | .leftToRight =>
      let own := nx + b.xPlacement
      ({ a with xAdvance := a.xAdvance + own }, { b with xAdvance := b.xAdvance - own, xPlacement := b.xPlacement - own })
    | .rightToLeft =>
      let own := b.xAdvance - nx - b.xPlacement
      ({ a with xAdvance := a.xAdvance + own, xPlacement := a.xPlacement + own }, { b with xAdvance := b.xAdvance - own })
    | .topToBottom =>
      let own := ny + b.yPlacement
      ({ a with yAdvance := a.yAdvance - own }, { b with yAdvance := b.yAdvance + own, yPlacement := b.yPlacement - own })
    | .bottomToTop =>
      let own := b.yAdvance + ny + b.yPlacement
      ({ a with yAdvance := a.yAdvance + own, yPlacement := a.yPlacement - own }, { b with yAdvance := b.yAdvance - own })
  let along (q : Spot) (d : Rat) : Spot := if s.direction.isHorizontal then { q with yPlacement := d } else { q with xPlacement := d }
  let across := if s.direction.isHorizontal then ey - ny else ex - nx
  let (a, b) := if isRightToLeft then ({ along a (-across) with on? := some j, isJoined := true, across? := none }, b)
    else (a, { along b across with on? := some i, isJoined := true, across? := none })
  return { p with spots := (p.spots.set! i a).set! j b }

/-- The last glyph before a mark that is no mark itself: the base that it combines with
(`gpos#lookup-type-4-subtable-mark-to-base-attachment-positioning/9`, `gpos#lookup-type-5-subtable-mark-to-ligature-attachment-positioning/15`). -/
def baseBefore (v : View) (k : Nat) : Option Nat :=
  { v with skips := fun x => !v.manner.seesBases && v.skips x || x.class_ = Gdef.GlyphClass.markGlyph }.last? k

/-- The base of a mark by a lookup that has anchors for some glyphs: that one, or with `Manner.passesParts` one of those before it, when it is one of several that came of a glyph and the lookup doesn't know it. A base alone
has to stand right behind the part before its own; for a ligature it is enough that it is not the first part. -/
def baseOf (v : View) (covers : Nat → Bool) (isLigature : Bool) (k : Nat) (found? : Option (Nat × Option Nat) := none) : Option Nat :=
  -- what was looked at before is not looked at again
  let last? := found?.filter (·.1 ≤ k)
  match { v with isOn := fun _ => true } |> (baseBefore · k) with
  | some b => if last?.any (b < ·.1) then last?.bind (·.2) else if v.items[b]?.any (v.isThere true) then goOn b else none
  | none => last?.bind (·.2)
where
  goOn (b : Nat) : Option Nat := go v.items.size b
  go : (left b : Nat) → Option Nat
    | 0, _ => none
    | left + 1, b => do
      let y ← v.items[b]?
      if !v.manner.passesParts || covers y.glyph || y.part ≤ 1 then return b
      let isNext := 0 < b && v.items[b - 1]?.any fun z => z.class_ ≠ Gdef.GlyphClass.markGlyph && z.part + 1 = y.part && z.ligature = y.ligature
      if isLigature || isNext then (baseBefore v b).bind (go left) else return b

/-- The subtable that an extension leads to, in the place of the extension (`gpos#lookup-type-9-subtable-positioning-subtable-extension/9`), and
never one more extension (`gpos#lookup-type-9-subtable-positioning-subtable-extension/6`). All of a lookup have one type
(`gpos#gpos-table-organization/22`, `gpos#lookup-type-9-subtable-positioning-subtable-extension/7`): one with another type than the first is left
out.
[`chapter2#lookup-table/6,11`, `gpos#gpos-table-organization/25`, `gpos#lookup-type-9-subtable-positioning-subtable-extension/1,8,10,11`, `gpos#overview/65`] -/
def positionSubtables (l : Lookup) : Read (List Gpos.LookupSubtable) := do
  let mut found := []
  let mut type? := none
  for p in (← l.subtableOffsets.toArray).toList do
    let some s ← orNone (some <$> p.read (Gpos.LookupSubtable.read l.lookupType)) | continue
    match s with
    | .extension (.format1 e) =>
      if e.extensionLookupType = Gpos.LookupType.positioningExtension ∨ type?.any (· ≠ e.extensionLookupType) then continue
      type? := some e.extensionLookupType
      if let some s ← orNone (some <$> e.extensionOffset.read (Gpos.LookupSubtable.read e.extensionLookupType)) then found := s :: found
    | s => found := s :: found
  return found.reverse

/-- All lookups of `GPOS`, by their numbers. -/
def positionSteps (lookups : Elems (Link Lookup)) : Read (Array (Step Gpos.LookupSubtable)) := do
  (← lookups.toArray).mapM fun l => do
    let some l ← l.get? | return ⟨{}, []⟩
    return ⟨⟨l.lookupFlag, l.markFilteringSet⟩, ← positionSubtables l⟩

/-- A lookup of `GPOS` at one glyph, by the first subtable that fits: the places after it, and the next glyph if there was one that did.
[`chapter2#chained-sequence-context-format-1-simple-glyph-contexts/27-29`, `chapter2#chained-sequence-context-format-2-class-based-glyph-contexts/25-27`,
`chapter2#chained-sequence-context-format-3-coverage-based-glyph-contexts/6-8`, `chapter2#common-formats-for-contextual-lookup-subtables/23`, `chapter2#coverage-table/3`,
`chapter2#lookup-table/25,26,28,30-33,44,51,74,79,81-83`, `chapter2#overview-1/23`, `chapter2#sequence-context-format-1-simple-glyph-contexts/23-25`,
`chapter2#sequence-context-format-2-class-based-glyph-contexts/28-30`, `chapter2#sequence-context-format-3-coverage-based-glyph-contexts/5-7`, `features_ae#tag-chws/14-16`,
`features_ko#tag-kern/20-22`, `features_uz#tag-vchw/14-16`, `features_uz#tag-vkrn/19-21`, `gpos#gpos-table-organization/39-41`,
`gpos#lookup-type-2-subtable-pair-adjustment-positioning/7,8,40`, `gpos#lookup-type-3-subtable-cursive-attachment-positioning/17`,
`gpos#lookup-type-4-subtable-mark-to-base-attachment-positioning/24,25,30,32`, `gpos#lookup-type-5-subtable-mark-to-ligature-attachment-positioning/5,28,30-32,35,36`,
`gpos#lookup-type-6-subtable-mark-to-mark-attachment-positioning/9,10,23,26`, `gpos#lookup-type-7-subtable-contextual-positioning/4,7`,
`gpos#lookup-type-8-subtable-chained-contexts-positioning/4`, `gpos#mark-array-table/7`, `gpos/GposLookupType enumeration/2`] -/
def position (s : Setting) (all : Array (Step Gpos.LookupSubtable)) (isOn : Item → Bool) (manner : Manner := {}) :
    (nesting : Nat) → (lookup k : Nat) → Page → Read (Page × Option Nat)
  | 0, _, _, _ => .error (.limit "lookups inside of each other")
  | nesting + 1, lookup, k, p => do
    let some step := all[lookup]? | return (p, none)
    let some x := p.items[k]? | return (p, none)
    let v : View := { items := p.items, skips := step.flags.skips s.definitions, isOn, manner := { manner with isPositioning := true } }
    let cost := 1 + step.subtables.length
    if cost > p.work then .error (.limit "work for a text")
    let before := p.work
    let p := { p with work := p.work - cost }
    let context (rules : List Rule) : Read (Option (Page × Nat)) := do
      let some (r, places) := rules.findSome? fun r => (v.places? r k).map (r, ·) | return none
      let p ← r.lookups.foldlM (init := p) fun p l => do
        let some k := places[l.sequenceIndex]? | return p
        return (← position s all isOn manner nesting l.lookupListIndex k p).1
      return some (p, (places.getLast?.getD k) + 1)
    -- what a mark is on is looked for once by all subtables of a lookup, and for the marks behind it from there on
    let look (t : Gpos.LookupSubtable) (p : Page) : Read Page := do
      if !manner.passesParts then return p
      let search (marks others : Link Coverage) (isLigature : Bool) : Read Page := do
        if (coverageIndex (← (← marks.get).ranges) x.glyph).isNone then return p
        let covered ← (← others.get).ranges
        return { p with found? := some (k, baseOf v (fun glyph => (coverageIndex covered glyph).isSome) isLigature k p.found?) }
      match t with
      | .markToBase (.format1 t) => search t.markCoverageOffset t.baseCoverageOffset false
      | .markToLigature (.format1 t) => search t.markCoverageOffset t.ligatureCoverageOffset true
      | _ => return p
    let rec first : List Gpos.LookupSubtable → Page → Read (Page × Option Nat)
      | [], p => return ({ p with work := before }, none)
      | t :: rest, p => do
        let p ← look t p
        let found ← match t with
          | .single t => do
            let some r ← singleValue x.glyph t | pure none
            pure (some (← p.change k (s.adjust · r), k + 1))
          | .pair t => do
            let some j := v.next? (k + 1) | pure none
            let some y := v.items[j]? | pure none
            let some (one, two, hasSecond) ← pairValues x.glyph y.glyph t | pure none
            let p ← p.change k (s.adjust · one)
            if hasSecond then pure (some (← p.change j (s.adjust · two), j + 1)) else pure (some (p, j))
          | .cursive t => do
            let some (i, j) := if s.joinsBackwards then (v.last? k).map (·, k) else (v.next? (k + 1)).map (k, ·) | pure none
            let (some x, some y) := (v.items[i]?, v.items[j]?) | pure none
            let (some own, some other) := (← joints x.glyph t, ← joints y.glyph t) | pure none
            let (some exit, some entry) := (← own.exitAnchorOffset.get?, ← other.entryAnchorOffset.get?) | pure none
            pure (some (← connect s p i j (has step.flags.flag LookupFlag.RIGHT_TO_LEFT) exit entry, k + 1))
          | .markToBase (.format1 t) => do
            let some (class_, mark) ← markOf t.markCoverageOffset t.markArrayOffset x.glyph | pure none
            let covered ← (← t.baseCoverageOffset.get).ranges
            let some b := baseOf v (fun glyph => (coverageIndex covered glyph).isSome) false k p.found? | pure none
            let some y := v.items[b]? | pure none
            let some index := coverageIndex covered y.glyph | pure none
            let bases ← t.baseArrayOffset.get
            if index ≥ bases.baseCount then pure none else
            let some base ← (← bases.baseRecords.get index).baseAnchorOffsets.linked? class_ | pure none
            pure (some (← attach s p k b mark base, k + 1))
          | .markToLigature (.format1 t) => do
            let some (class_, mark) ← markOf t.markCoverageOffset t.markArrayOffset x.glyph | pure none
            let covered ← (← t.ligatureCoverageOffset.get).ranges
            let some b := baseOf v (fun glyph => (coverageIndex covered glyph).isSome) true k p.found? | pure none
            let some y := v.items[b]? | pure none
            let some index := coverageIndex covered y.glyph | pure none
            let some parts ← (← t.ligatureArrayOffset.get).ligatureAttachOffsets.linked? index | pure none
            if parts.componentCount = 0 then pure none else
            -- the component that the mark was on, or the last one
            let isOwn := x.ligature ≠ 0 ∧ x.ligature = y.ligature ∧ x.component ≠ 0
            let part := (if isOwn then min x.component parts.componentCount else parts.componentCount) - 1
            let some base ← (← parts.componentRecords.get part).ligatureAnchorOffsets.linked? class_ | pure none
            pure (some (← attach s p k b mark base, k + 1))
          | .markToMark (.format1 t) => do
            let some (class_, mark) ← markOf t.mark1CoverageOffset t.mark1ArrayOffset x.glyph | pure none
            let flags : Flags := if manner.seesBases then { step.flags with flag := step.flags.flag - step.flags.flag % 0x10 } else step.flags
            let some b := { v with skips := flags.skips s.definitions }.last? k | pure none
            let some y := v.items[b]? | pure none
            if manner.needsMarks && y.class_ ≠ Gdef.GlyphClass.markGlyph then pure none else
            let some index := coverageIndex (← (← t.mark2CoverageOffset.get).ranges) y.glyph | pure none
            let marks ← t.mark2ArrayOffset.get
            if index ≥ marks.mark2Count || manner.keepsComponents && x.isApartFrom y then pure none else
            let some base ← (← marks.mark2Records.get index).mark2AnchorOffsets.linked? class_ | pure none
            pure (some (← attach s p k b mark base, k + 1))
          | .contextual t => context (← rulesOf x.glyph t)
          | .chainedContexts t => context (← chainedRulesOf x.glyph t)
          | .extension _ => pure none
        match found with
        | some (p, next) => return (p, some next)
        | none => first rest p
    first step.subtables p

/-- A lookup over a whole text.
[`chapter2#lookup-table/15-18,23,24,27,53`, `gpos#gpos-table-organization/33,36-38`, `gpos#lookup-type-6-subtable-mark-to-mark-attachment-positioning/13,14`] -/
def positionAll (s : Setting) (all : Array (Step Gpos.LookupSubtable)) (isOn : Item → Bool) (lookup : Nat) (p : Page) (manner : Manner := {}) : Read Page := do
  let some step := all[lookup]? | return p
  go (fun x => isOn x && !step.flags.skips s.definitions x) p.work 0 { p with found? := none }
where
  go (is : Item → Bool) : (left k : Nat) → Page → Read Page
    | 0, _, _ => .error (.limit "work for a text")
    | left + 1, k, p => do
      if k ≥ p.items.size then return p
      if !p.items[k]?.any is then return ← go is left (k + 1) p
      match ← position s all isOn manner mostNesting lookup k p with
      | (p, some next) => go is left (max next (k + 1)) p
      | (p, none) => go is left (k + 1) p

/-- Where a glyph `q` that is attached to another one, `o`, is in the end: with the other one's placement, and for a mark without what is between their pens. -/
def Page.beside (p : Page) (d : Direction) (k j : Nat) (q o : Spot) : Spot :=
  if q.isJoined then
    if d.isHorizontal then { q with yPlacement := q.yPlacement + o.yPlacement } else { q with xPlacement := q.xPlacement + o.xPlacement }
  else
    -- the pen goes over the glyphs from the left and from the top, also where the text begins at the other end: then it is behind a glyph before it comes to the ones before that in the text
    let low := min j k
    let between := if d.isReversed then List.range' (low + 1) (max j k - low) else List.range' low (max j k - low)
    let sum (f : Spot → Rat) := (between.map fun i => f (p.spots[i]?.getD {})).foldl (· + ·) 0
    let sign : Rat := (if d.isReversed then 1 else -1) * (if j ≤ k then 1 else -1)
    let (ox, oy) := match q.across? with
      | some across => if d.isHorizontal then (o.xPlacement, across) else (across, o.yPlacement)
      | none => (o.xPlacement, o.yPlacement)
    -- a height above 0 moves the pen down
    { q with xPlacement := q.xPlacement + ox + sign * sum (·.xAdvance)
             yPlacement := q.yPlacement + oy - sign * sum (·.yAdvance) }

/-- Glyphs can be attached in chains, so the ones that they are on come first. -/
def Page.settled (p : Page) (d : Direction) : (left k : Nat) → Spot
  | 0, k => p.spots[k]?.getD {}
  | left + 1, k =>
    let q := p.spots[k]?.getD {}
    match q.on? with
    | none => q
    | some j => p.beside d k j q (p.settled d left j)

/-- The same for an engine that goes only so many steps along a chain: one glyph after the other is put where it belongs, and the one at which the steps end keeps the place that it has. -/
def Page.settledWithin (p : Page) (d : Direction) (most : Nat) : Array Spot := (List.range p.spots.size).foldl (fun spots k => go most spots k) (p.spots.map whole)
where
  -- what a mark had from its base when it was attached is its own from then on, also where glyphs hang on each other in a circle
  whole (q : Spot) : Spot := match q.on?, q.across? with
    | some _, some across => { (if d.isHorizontal then { q with yPlacement := q.yPlacement + across } else { q with xPlacement := q.xPlacement + across }) with across? := some 0 }
    | _, _ => q
  go : (left : Nat) → Array Spot → (k : Nat) → Array Spot
    | left, spots, k =>
      let q := spots[k]?.getD {}
      match q.on? with
      | none => spots
      | some j =>
        let spots := spots.modify k fun q => { q with on? := none }
        match left with
        | 0 => spots
        | left + 1 =>
          let spots := go left spots j
          spots.modify k fun _ => { p.beside d k j q (spots[j]?.getD {}) with on? := none }

/-- The places of all glyphs when every lookup is done.
[`gpos#lookup-type-4-subtable-mark-to-base-attachment-positioning/10`] -/
def Page.settle (p : Page) (d : Direction) (most? : Option Nat := none) : Array Spot := match most? with
  | some most => p.settledWithin d most
  | none => (Array.range p.spots.size).map fun k => p.settled d p.spots.size k

/-- Where a caret can stand inside of a ligature (`gdef#ligature-caret-list-table`): one place less than it has components, in the order of the
coordinates, each in design units, by a point of the outline, or with corrections. The coordinate is along the line.
[`gdef#example-5-caretvalueformat2-table/2`, `gdef#example-6-caretvalueformat3-table/1`, `gdef#item-variation-store-table/5`, `gdef#ligature-caret-list-table/3,10-13,17,19,22,26`,
`gdef#overview/30,33,35`] -/
def carets (s : Setting) (list : Gdef.LigCaretList) (glyph : Nat) : Read (List Rat) := do
  let some k := coverageIndex (← (← list.coverageOffset.get).ranges) glyph | return []
  let some g ← list.ligGlyphOffsets.linked? k | return []
  (← g.caretValueOffsets.toArray).toList.filterMapM fun l => do
    match ← l.get with
    | .format1 c => return some (c.coordinate : Rat)
    | .format2 c => return (← s.pointOf glyph c.caretValuePointIndex).map fun (x, y) => if s.direction.isHorizontal then x else y
    | .format3 c => return some (c.coordinate + (← s.correction (if s.direction.isHorizontal then s.xPpem? else s.yPpem?) c.deviceOffset))

end Fonts.Layout
