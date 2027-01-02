import Fonts.Layout.Glyphs
import Fonts.Variations.Store
import Fonts.Gen.Gdef

/-!
# Glyphs of a text, and where a lookup applies

What `chapter2` of the OpenType specification says of lookups that substitute and lookups that position: which glyphs they pass over
(`chapter2#lookup-table`), and the contexts in which they do something (`chapter2#common-formats-for-contextual-lookup-subtables`). What
they do then is in `Fonts.Layout.Substitute` and `Fonts.Layout.Position`.
-/

namespace Fonts

/-- The first element that is asked for. -/
def Elems.find? {α : Type} (a : Elems α) (is : α → Bool) : Read (Option α) := go 0 a.count
where
  go (k : Nat) : (left : Nat) → Read (Option α)
    | 0 => return none
    | left + 1 => do
      let x ← a.get k
      if is x then return some x else go (k + 1) left

/-- An element that a link leads to, if the array has one at this place and its offset is not 0. -/
def Elems.linked? {α : Type} (a : Elems (Link α)) (k : Nat) : Read (Option α) := do
  if k < a.count then (← a.get k).get? else return none

namespace Layout

open Common

/-- Whether lookups see a character that nobody sees. OpenType says nothing of such characters, so for it all are seen like any other one; an engine can have it otherwise (`Layout.Profile.veils`). -/
inductive Veil where
  /-- As any other glyph. -/
  | seen
  /-- No lookup sees it, but one that names it. -/
  | hidden
  /-- Only lookups of `GPOS` don't see it. -/
  | hiddenInPositions
  /-- `U+200D` and `U+200C`: that depends on the feature (`Manner`). -/
  | joiner
  | nonJoiner
deriving Repr, DecidableEq, Inhabited

/-- A glyph of a text while features are applied. -/
structure Item where
  glyph : Nat
  /-- The character that it stands for: the first one of those that it was made from. -/
  char : Nat := 0
  /-- The place in the text of that character, and those of the first and the last one of all that it stands for. -/
  origin : Nat := 0
  cluster : Nat := 0
  last : Nat := 0
  /-- Its class of `GDEF` (`Gdef.GlyphClass`), or what takes its place in a font without classes. -/
  class_ : Nat := 0
  /-- The features that are on for it, each with its value. -/
  features : List (Tag × Nat) := []
  /-- What somebody asks for the part of the text that it is in, for an engine in which that counts beside what its place in a syllable says (`Layout.Profile.usersDecide`). -/
  asked : List (Tag × Nat) := []
  /-- The number of the ligature that it is, or that it is a mark on. 0 is none. -/
  ligature : Nat := 0
  /-- The component of this ligature that a mark is on, from 1 on. -/
  component : Nat := 0
  /-- How many components it has itself. -/
  components : Nat := 1
  /-- Whether a lookup made it. -/
  isMade : Bool := false
  /-- Whether Apple's rules deleted it at some time, for an engine in which it stays so whatever its glyph becomes afterwards (`Apple.MorphManner.staysDeleted`). -/
  isDeleted : Bool := false
  /-- Whether it is a ligature: a virama that became part of one is no longer seen. -/
  isLigature : Bool := false
  /-- Whether it is a ligature of more than marks, and so no mark itself, whatever its first character is. -/
  isLetter : Bool := false
  /-- Whether that ligature is of one component: of a letter alone, of one with its marks, or of marks alone (`Manner.countsLetters`). -/
  isSingle : Bool := false
  /-- Whether it is the main consonant of its syllable, or a ligature with it, for script models that look for one. -/
  isMain : Bool := false
  /-- Whether it begins a new cluster, as the sequence that it ends is forbidden. -/
  isApart : Bool := false
  /-- The number of its syllable or cluster, for script models that have them, and what a model knows of it. -/
  syllable : Nat := 0
  classes : List String := []
  place : Nat := 0
  veil : Veil := .seen
  /-- For the first glyph of a cluster that needs a dotted circle: how many of its glyphs stand before that. -/
  circle? : Option Nat := none
  /-- Which of the page's kinds of clusters it is part of. -/
  kind : String := ""
  /-- Which one it is of the glyphs that came of one, from 1 on; for those of a glyph on a component of a ligature one more than the number of that. -/
  part : Nat := 0
deriving Repr, DecidableEq, Inhabited

/-- What `GDEF` says of glyphs (`gdef#overview`): their classes, the classes of marks, the sets of marks, and the store with what values
change by in an instance.
[`gdef#mark-attachment-class-definition-table/1`, `gdef#overview/45`] -/
structure Definitions where
  /-- Nothing for a font without classes: then they are the client's to say. -/
  classes? : Option Ranges := none
  markClasses : Ranges := []
  markSets : Array Ranges := #[]
  /-- Whether a lookup that names a set which the font does not have goes over all marks, or by its other flags, as though it named none. By the page a set says which marks are seen, and one that is not there has none. -/
  forgivesSets : Bool := false
  variations? : Option ItemVariations := none
deriving Inhabited

/-- What a lookup, a condition or a mapping of characters is in a format that nobody knows: nothing. -/
def orUnknown {α : Type} : Read (Option α) → Read (Option α)
  | .error (.version _) => return none
  | r => r

/-- An item variation store at an offset of a table, or nothing for an offset of 0. -/
def _root_.Fonts.Font.store? (f : Font) (table : Bytes) (offset : Nat) : Read (Option ItemVariations) := do
  if offset = 0 then return none else some <$> ItemVariations.read (← table.drop offset) (← f.axisCount)

/-- `GDEF`, or nothing where there is none.
[`chapter2#device-and-variationindex-tables/16`, `chapter2#opentype-layout-and-font-variations/8`, `gdef#item-variation-store-table/7`, `gdef#overview/11,56,57`,
`gpos#gpos-table-and-opentype-font-variations/14`, `jstf#jstf-table-and-opentype-font-variations/18`] -/
def definitionsOf (f : Font) : Read Definitions := do
  let some (b, h) ← f.known? (.of "GDEF") Gdef.Header.read | return {}
  let ranges (l : Link ClassDef) : Read (Option Ranges) := do (← l.get?).mapM ClassDef.ranges
  let sets ← match h.markGlyphSetsDefOffset with
    | some l => match ← l.get? with
      | some sets => do (← sets.coverageOffsets.toArray).mapM fun l => do (← l.get).ranges
      | none => pure #[]
    | none => pure #[]
  let variations? ← match h.itemVarStoreOffset with
    | some l => f.store? b l.offset
    | none => pure none
  return { classes? := ← ranges h.glyphClassDefOffset, markClasses := (← ranges h.markAttachClassDefOffset).getD [],
           markSets := sets, variations? }

/-- The class of a glyph. A font without classes leaves it to the client (`gdef#overview`), which takes a glyph of several characters for
a ligature, one of a character that combines for a mark, and any other for a base.
[`gdef#glyph-class-definition-table/2`, `gdef#overview/24`] -/
def Definitions.classOf (d : Definitions) (glyph : Nat) (isMark isLigature : Bool) : Nat :=
  match d.classes? with
  | some classes => Common.classOf classes glyph
  | none => if isMark then Gdef.GlyphClass.markGlyph else if isLigature then Gdef.GlyphClass.ligatureGlyph else Gdef.GlyphClass.baseGlyph

/-- The qualifiers of a lookup.
[`chapter2#lookup-table/41`, `gdef#mark-glyph-sets-table/5`] -/
structure Flags where
  flag : Nat := 0
  markSet? : Option Nat := none
deriving Repr, Inhabited

/-- Whether a lookup passes over a glyph, as though it were not there (`chapter2#lookup-table/60,62,64`). To ignore all marks counts before a
set of marks, and a set of them before a class. A set that the font does not have has no glyph (`chapter2#lookup-table/59,61,63` ask fonts for
the tables).
[`chapter2#lookup-table/50,58,65,66`, `gdef#mark-glyph-sets-table/1`, `gdef#overview/22,46,49`, `script-bengali#base-elements/11,12,14,15`, `script-devanagari#base-elements/11,12,14,15`,
`script-gujarati#base-elements/11,12,14,15`, `script-gurmukhi#base-elements/11,12,14,15`, `script-kannada#base-elements/11,12,14,15`, `script-malayalam#base-elements/11,12,14,15`,
`script-oriya#base-elements/11,12,14,15`, `script-tamil#base-elements/11,12,14,15`, `script-telugu#base-elements/11,12,14,15`] -/
def Flags.skips (f : Flags) (d : Definitions) (x : Item) : Bool :=
  if x.class_ = Gdef.GlyphClass.baseGlyph then has f.flag LookupFlag.IGNORE_BASE_GLYPHS
  else if x.class_ = Gdef.GlyphClass.ligatureGlyph then has f.flag LookupFlag.IGNORE_LIGATURES
  else if x.class_ = Gdef.GlyphClass.markGlyph then
    if has f.flag LookupFlag.IGNORE_MARKS then true
    else if has f.flag LookupFlag.USE_MARK_FILTERING_SET && !(d.forgivesSets && (f.markSet?.bind (d.markSets[·]?)).isNone) then
      (coverageIndex ((f.markSet?.bind (d.markSets[·]?)).getD []) x.glyph).isNone
    else
      let class_ := (f.flag &&& LookupFlag.MARK_ATTACHMENT_CLASS_FILTER) / 0x100
      class_ ≠ 0 ∧ Common.classOf d.markClasses x.glyph ≠ class_
  else false

/-- What says which glyph can stand at a place of a sequence. -/
abbrev Test := Nat → Bool

/-- A sequence that a contextual lookup looks for, without its first glyph, and what is done with it: lookups, each with the place in the
sequence. The glyphs before it are in reverse order: the nearest one is the first
(`chapter2#chained-sequence-context-format-1-simple-glyph-contexts`).
[`chapter2#common-formats-for-contextual-lookup-subtables/5,20`, `chapter2#lookup-table/22,35`, `gsub#overview/32`] -/
structure Rule where
  before : List Test := []
  input : List Test
  after : List Test := []
  lookups : List SequenceLookup

def tests (glyphs : Elems Nat) (is : Nat → Test) : Read (List Test) := return (← glyphs.toArray).toList.map is

/-- A glyph of a set. -/
def isOf (ranges : Ranges) : Test := fun glyph => (coverageIndex ranges glyph).isSome

/-- A glyph of a class. -/
def hasClass (classes : Ranges) (class_ : Nat) : Test := fun glyph => Common.classOf classes glyph = class_

def coverages (offsets : Elems (Link Coverage)) : Read (List Ranges) := do
  (← offsets.toArray).toList.mapM fun l => do (← l.get).ranges

def classes (offset : Link ClassDef) : Read Ranges := do return (← (← offset.get?).mapM ClassDef.ranges).getD []

/-- The sequences that begin with a glyph, in the order in which they are tried: the first one that fits counts
(`chapter2#sequence-context-format-1-simple-glyph-contexts/5,10,13`, `chapter2#sequence-context-format-2-class-based-glyph-contexts`,
`chapter2#sequence-context-format-3-coverage-based-glyph-contexts`). There can be less sets than glyphs or classes, and those without a set
begin none.
[`chapter2#chained-sequence-context-format-1-simple-glyph-contexts/8,17,19`, `chapter2#chained-sequence-context-format-2-class-based-glyph-contexts/18`,
`chapter2#common-formats-for-contextual-lookup-subtables/12-15`, `chapter2#sequence-context-format-1-simple-glyph-contexts/1-4,6-9,11,12,14,15`,
`chapter2#sequence-context-format-2-class-based-glyph-contexts/1,2,4,6-9,14-17,20-24`, `chapter2#sequence-context-format-3-coverage-based-glyph-contexts/1-4`,
`gpos#lookup-type-7-subtable-contextual-positioning/10,15,19-21,26,30,31,35,42`, `gpos#lookup-type-8-subtable-chained-contexts-positioning/15`,
`gsub#lookup-type-5-subtable-contextual-substitution/25,30,34-36,40,44,45,49,56`, `gsub#lookup-type-6-subtable-chained-contexts-substitution/9,16`, `gsub#overview/33`] -/
def rulesOf (glyph : Nat) : SequenceContext → Read (List Rule)
  | .format1 t => do
    let some k := coverageIndex (← (← t.coverageOffset.get).ranges) glyph | return []
    let some set ← t.seqRuleSetOffsets.linked? k | return []
    (← set.seqRuleOffsets.toArray).toList.mapM fun l => do
      let r ← l.get
      return { input := ← tests r.inputSequence fun g => (· = g), lookups := (← r.seqLookupRecords.toArray).toList }
  | .format2 t => do
    let some _ := coverageIndex (← (← t.coverageOffset.get).ranges) glyph | return []
    let own ← classes t.classDefOffset
    let some set ← t.classSeqRuleSetOffsets.linked? (Common.classOf own glyph) | return []
    (← set.classSeqRuleOffsets.toArray).toList.mapM fun l => do
      let r ← l.get
      return { input := ← tests r.inputSequence (hasClass own), lookups := (← r.seqLookupRecords.toArray).toList }
  | .format3 t => do
    let first :: rest ← coverages t.coverageOffsets | return []
    if isOf first glyph then return [{ input := rest.map isOf, lookups := (← t.seqLookupRecords.toArray).toList }] else return []

/-- The same with glyphs before the sequence and after it (`chapter2#chained-sequence-context-format-1-simple-glyph-contexts/5,18,21`,
`chapter2#chained-sequence-context-format-2-class-based-glyph-contexts`,
`chapter2#chained-sequence-context-format-3-coverage-based-glyph-contexts`).
[`chapter2#chained-sequence-context-format-1-simple-glyph-contexts/1,3,4,6,7,17,19,20,22,23`, `chapter2#chained-sequence-context-format-2-class-based-glyph-contexts/1-7,9-12,17,19-21`,
`chapter2#chained-sequence-context-format-3-coverage-based-glyph-contexts/1-5`, `chapter2#sequence-context-format-1-simple-glyph-contexts/9,11`,
`gpos#lookup-type-8-subtable-chained-contexts-positioning/3,8,10,11,14,16-18,21-23,27`, `gsub#lookup-type-6-subtable-chained-contexts-substitution/3,11,12,15,17-19,22-24,28`,
`gsub#overview/36,37`] -/
def chainedRulesOf (glyph : Nat) : ChainedSequenceContext → Read (List Rule)
  | .format1 t => do
    let some k := coverageIndex (← (← t.coverageOffset.get).ranges) glyph | return []
    let some set ← t.chainedSeqRuleSetOffsets.linked? k | return []
    (← set.chainedSeqRuleOffsets.toArray).toList.mapM fun l => do
      let r ← l.get
      let is (glyphs : Elems Nat) := tests glyphs fun g => (· = g)
      return { before := ← is r.backtrackSequence, input := ← is r.inputSequence, after := ← is r.lookaheadSequence,
               lookups := (← r.seqLookupRecords.toArray).toList }
  | .format2 t => do
    let some _ := coverageIndex (← (← t.coverageOffset.get).ranges) glyph | return []
    let own ← classes t.inputClassDefOffset
    let some set ← t.chainedClassSeqRuleSetOffsets.linked? (Common.classOf own glyph) | return []
    let before ← classes t.backtrackClassDefOffset
    let after ← classes t.lookaheadClassDefOffset
    (← set.chainedClassSeqRuleOffsets.toArray).toList.mapM fun l => do
      let r ← l.get
      return { before := ← tests r.backtrackSequence (hasClass before), input := ← tests r.inputSequence (hasClass own),
               after := ← tests r.lookaheadSequence (hasClass after), lookups := (← r.seqLookupRecords.toArray).toList }
  | .format3 t => do
    let first :: rest ← coverages t.inputCoverageOffsets | return []
    if !isOf first glyph then return []
    return [{ before := (← coverages t.backtrackCoverageOffsets).map isOf, input := rest.map isOf,
              after := (← coverages t.lookaheadCoverageOffsets).map isOf, lookups := (← t.seqLookupRecords.toArray).toList }]

/-- How the lookups of a feature go over a text, for characters that have a veil and for scripts that are cut into syllables. -/
structure Manner where
  isPositioning : Bool := false
  /-- Whether they pass over `U+200D` in an input sequence. In the context of one they always do. -/
  passesJoiner : Bool := false
  /-- Whether they pass over `U+200C` in the context of a sequence. In the sequence itself only `GPOS` does. -/
  passesNonJoiner : Bool := false
  /-- Whether they see only the syllable that their first glyph is in. -/
  isInside : Bool := false
  /-- Whether marks on different components of a ligature have nothing to do with each other: they become no ligature, and one is not put on the other. -/
  keepsComponents : Bool := false
  /-- Whether a glyph for which a multiple substitution has a sequence of none goes away. By the page "the use of multiple substitution for deletion of an input glyph is prohibited"
  (`gsub#lookup-type-2-subtable-multiple-substitution`), and such a sequence does nothing. -/
  deletes : Bool := false
  /-- Whether a mark behind several glyphs that came of one can be on any of them: on the last one that the lookup has an anchor for. -/
  passesParts : Bool := false
  /-- Whether the search for what a mark is on passes over marks alone, and for another mark over no base and no ligature, whatever the flags of the lookup say. By the page a lookup sees no glyph that they name
  (`chapter2#lookup-table/60`). -/
  seesBases : Bool := false
  /-- Whether only a mark by its class can carry another one, whatever the coverage table says. -/
  needsMarks : Bool := false
  /-- Whether the glyphs that came of one letter are one component of a ligature together, and a mark behind a ligature is on its last one without being counted among its components. -/
  countsLetters : Bool := false
  /-- Whether a lookup that goes from the end of a text to its start does nothing where a context asks for it. -/
  lacksReverseInside : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- Whether a glyph is passed over that no rule names.
[`script-bengali#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/4`, `script-devanagari#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/4`,
`script-gujarati#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/4`, `script-gurmukhi#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/4`,
`script-kannada#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/4`, `script-malayalam#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/4`,
`script-oriya#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/4`, `script-tamil#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/4`,
`script-telugu#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping/4`] -/
def Manner.passes (m : Manner) (isInput : Bool) (x : Item) : Bool := match x.veil with
  | .seen => false
  | .hidden => true
  | .hiddenInPositions => m.isPositioning
  | .joiner => !isInput || m.passesJoiner
  | .nonJoiner => m.isPositioning || !isInput && m.passesNonJoiner

/-- How a lookup of several features goes over a text: it passes over what all of them pass over, and the first one says whether it stays in a syllable. -/
def Manner.ofAll : List Manner → Manner
  | [] => {}
  | a :: rest => rest.foldl (init := a) fun a b => { a with passesJoiner := a.passesJoiner && b.passesJoiner, passesNonJoiner := a.passesNonJoiner && b.passesNonJoiner }

/-- What a lookup sees of a text: which glyphs it passes over, and for which it is on. -/
structure View where
  items : Array Item
  skips : Item → Bool
  isOn : Item → Bool
  manner : Manner := {}
  /-- The syllable that it sees, if it sees only one. -/
  within? : Option Nat := none

/-- Whether a glyph can be one of a sequence: the lookup has to be on for all glyphs of an input sequence, and not for those before it or after it (`chapter2#lookup-table/36`).
[`chapter2#lookup-table/21,37`] -/
def View.isThere (v : View) (isInput : Bool) (x : Item) : Bool := v.within?.all (· = x.syllable) && (!isInput || v.isOn x)

/-- The first glyph from a place on that is so. -/
def View.after? (v : View) (is : Item → Bool) (k : Nat) : Option Nat := go (v.items.size - k) k
where
  go : (left k : Nat) → Option Nat
    | 0, _ => none
    | left + 1, k => if v.items[k]?.any is then some k else go left (k + 1)

/-- The last glyph before a place that is so. -/
def View.before? (v : View) (is : Item → Bool) (k : Nat) : Option Nat := go (min k v.items.size)
where
  go : (k : Nat) → Option Nat
    | 0 => none
    | k + 1 => if v.items[k]?.any is then some k else go k

/-- The next glyph from a place on that is not passed over, if it can be one of an input sequence: the second glyph of a pair. -/
def View.next? (v : View) (k : Nat) : Option Nat :=
  (v.after? (fun x => !v.skips x && !v.manner.passes true x) k).filter fun k => v.items[k]?.any (v.isThere true)

/-- The last glyph before a place that is not passed over, in the same way: the base of a mark. -/
def View.last? (v : View) (k : Nat) : Option Nat :=
  (v.before? (fun x => !v.skips x && !v.manner.passes true x) k).filter fun k => v.items[k]?.any (v.isThere true)

/-- Whether a glyph fits, and whether the search for one ends at it: that is at each one which is not passed over, and also at one that is, if the rule names it. -/
def View.fits (v : View) (isInput : Bool) (is : Test) (x : Item) : Bool := is x.glyph && v.isThere isInput x
/-- [`chapter2#chained-sequence-context-format-1-simple-glyph-contexts/10`, `chapter2#chained-sequence-context-format-2-class-based-glyph-contexts/14`, `chapter2#lookup-table/57`] -/
def View.ends (v : View) (isInput : Bool) (is : Test) (x : Item) : Bool := !v.skips x && (v.fits isInput is x || !v.manner.passes isInput x)

/-- The places of glyphs that fit, one after the other from a place on, or none if one does not fit.
[`chapter2#common-formats-for-contextual-lookup-subtables/10`] -/
def View.follow (v : View) (isInput : Bool) : List Test → (k : Nat) → Option (List Nat)
  | [], _ => some []
  | is :: rest, k => do
    let k ← v.after? (v.ends isInput is) k
    if v.items[k]?.any (v.fits isInput is) then return k :: (← v.follow isInput rest (k + 1)) else none

/-- The same towards the start.
[`chapter2#chained-sequence-context-format-1-simple-glyph-contexts/11`, `chapter2#chained-sequence-context-format-2-class-based-glyph-contexts/15`,
`gpos#lookup-type-8-subtable-chained-contexts-positioning/5`, `gsub#lookup-type-6-subtable-chained-contexts-substitution/6`] -/
def View.precede (v : View) : List Test → (k : Nat) → Bool
  | [], _ => true
  | is :: rest, k => match v.before? (v.ends false is) k with
    | some k => v.items[k]?.any (v.fits false is) && v.precede rest k
    | none => false

/-- Whether two glyphs of one sequence can be marks on different things: with `Manner.keepsComponents` a mark on a component of a ligature goes together with others on that one alone, unless a lookup of `GSUB` passes over the
ligature itself, and one that is on no component never with one that is. That `GPOS` has no such exception follows `match_input` of HarfBuzz 15.2.0 (https://github.com/harfbuzz/harfbuzz/blob/ed51d202cfd0c29372d3ee056eb0dc715688a410/src/hb-ot-layout-gsubgpos.hh#L2056). -/
def View.areTogether (v : View) (k : Nat) (rest : List Nat) : Bool := !v.manner.keepsComponents || match v.items[k]? with
  | none => true
  | some x =>
    let isOn (z : Item) : Bool := z.ligature ≠ 0 && z.component ≠ 0
    rest.all fun j => v.items[j]?.any fun y =>
      if isOn x then y.ligature = x.ligature && y.component = x.component || !v.manner.isPositioning && (ligatureOf x k).any v.skips else !isOn y || y.ligature = x.ligature
where
  /-- The ligature that a glyph before a place is on. -/
  ligatureOf (x : Item) : Nat → Option Item
    | 0 => none
    | j + 1 => match v.items[j]? with
      | some z => if z.ligature = x.ligature && z.component = 0 then some z else ligatureOf x j
      | none => none

/-- The places of the glyphs of a rule's sequence, its first one at a place. All of it has to be there before anything is done
(`chapter2#common-formats-for-contextual-lookup-subtables/7,22`).
[`chapter2#chained-sequence-context-format-1-simple-glyph-contexts/9`, `chapter2#chained-sequence-context-format-2-class-based-glyph-contexts/13`, `chapter2#lookup-table/55,77`,
`chapter2#sequence-context-format-1-simple-glyph-contexts/22`] -/
def View.places? (v : View) (r : Rule) (k : Nat) : Option (List Nat) := do
  let rest ← v.follow true r.input (k + 1)
  let last := rest.getLast?.getD k
  let _ ← v.follow false r.after (last + 1)
  if v.areTogether k rest && v.precede r.before k then some (k :: rest) else none

end Layout
end Fonts
