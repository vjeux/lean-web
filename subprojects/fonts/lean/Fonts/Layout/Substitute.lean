import Fonts.Layout.Match
import Fonts.Gen.Gsub

/-!
# `GSUB`: other glyphs for some

What each lookup of `GSUB` does with the glyphs of a text (the page `gsub` of the OpenType specification). A lookup goes over all glyphs
before the next one begins, and its subtables are tried in order at each glyph: the first one that fits counts, and the next glyph is
the one after the sequence that fitted (`chapter2#lookup-table`).
-/

namespace Fonts

/-- Whether a table with a format that is not known is left out: the others still count. -/
def orNone {α : Type} : Read (Option α) → Read (Option α)
  | .error (.broken _) => .ok none
  | r => r

namespace Layout

open Common Gsub

/-- A text while lookups go over it. -/
structure Buffer where
  items : Array Item := #[]
  /-- The next number for a ligature. -/
  nextLigature : Nat := 1
  /-- How much work is left (spec 064, Annex G): lookups can start each other. -/
  work : Nat := 1000000
  /-- The last number that chance gave (`nextByChance`). -/
  seed : Nat := 1
  /-- Whether the numbers of its glyphs go on in one direction (`Clusters.isMonotone`), which says what becomes of the number of a glyph that goes away. -/
  isMonotone : Bool := false
deriving Inhabited

namespace Buffer

def spend (b : Buffer) (cost : Nat := 1) : Read Buffer :=
  if cost ≤ b.work then .ok { b with work := b.work - cost } else .error (.limit "work for a text")

/-- A glyph that takes the place of another one. Its class is that of the font, or without one what its characters say. -/
def make (d : Definitions) (x : Item) (glyph : Nat) : Item :=
  { x with glyph, isMade := true, veil := .seen, class_ := d.classOf glyph (x.class_ = Gdef.GlyphClass.markGlyph) (x.class_ = Gdef.GlyphClass.ligatureGlyph) }

/-- How many glyphs in a row have a number: those at the places that `at_` gives from `n` on, at most `left` of them. -/
def alike (b : Buffer) (number : Item → Nat) (is : Nat) (at_ : Nat → Nat) : (left n : Nat) → Nat
  | 0, n => n
  | left + 1, n => if b.items[at_ n]?.any (number · = is) then alike b number is at_ left (n + 1) else n

/-- Some glyphs in a row, each changed. -/
def change (b : Buffer) (first count : Nat) (f : Item → Item) : Array Item := (List.range' first count).foldl (·.modify · f) b.items

/-- Glyphs that become one, where numbers go on in one direction: from the first one to the last one, and beside them as far as the numbers at the two ends go, all are of the same characters from now on. -/
def merged (b : Buffer) (first last : Nat) : Buffer := (do
  if !b.isMonotone then none
  let (x, y) := (← b.items[first]?, ← b.items[last]?)
  let less := b.alike (·.cluster) x.cluster (first - 1 - ·) first 0
  let more := b.alike (·.cluster) y.cluster (last + 1 + ·) (b.items.size - last - 1) 0
  let (start, count) := (first - less, less + (last + 1 - first) + more)
  let own := (List.range' start count).filterMap (b.items[·]?)
  let cluster := own.foldl (fun least (y : Item) => min least y.cluster) x.cluster
  let last := own.foldl (fun most (y : Item) => max most y.last) x.last
  return { b with items := b.change start count fun x => { x with cluster, last } }).getD b

/-- The glyphs around one that goes away. Those before it with one number get its number if that is lower, unless the glyph behind it has the same, so that no character is without a glyph; and the first one of a text gives
its number to those behind it where numbers go on in one direction. -/
def around (b : Buffer) (k : Nat) : Array Item := (do
  let x ← b.items[k]?
  let number (y : Item) : Nat := if b.isMonotone then y.cluster else y.origin
  let give (y : Item) : Item := { y with cluster := min y.cluster x.cluster, last := max y.last x.last, origin := min y.origin x.origin }
  if b.items[k + 1]?.any (number · = number x) then none
  if k > 0 then
    let y ← b.items[k - 1]?
    if number y ≤ number x then none
    let count := b.alike number (number y) (k - 1 - ·) k 0
    return b.change (k - count) count give
  if !b.isMonotone then none
  let y ← b.items[k + 1]?
  return b.change (k + 1) (b.alike number (number y) (k + 1 + ·) (b.items.size - k - 1) 0) give).getD b.items

end Buffer

/-- One glyph for another one (`gsub#lookup-type-1-subtable-single-substitution`): a number that is added, modulo 65536, or the glyph at the
coverage index in an array that has as many as the coverage table (`gsub#lookup-type-1-subtable-single-substitution/20`,
`gsub#example-3-singlesubstformat2-subtable/5`). A glyph without one keeps its own.
[`features_ko#tag-ornm/13`, `features_pt#tag-rvrn/31`, `gsub#example-2-singlesubstformat1-subtable/2`, `gsub#lookup-type-1-subtable-single-substitution/1,7,9,11-14,18,21`,
`gsub#lookup-type-8-subtable-reverse-chained-contexts-single-substitution/20`, `gsub#overview/16`] -/
def single (glyph : Nat) : SingleSubst → Read (Option Nat)
  | .format1 t => do
    let covered := coverageIndex (← (← t.coverageOffset.get).ranges) glyph
    return covered.map fun _ => ((glyph + t.deltaGlyphID) % 0x10000).toNat
  | .format2 t => do
    let some k := coverageIndex (← (← t.coverageOffset.get).ranges) glyph | return none
    if k < t.substituteGlyphIDs.count then some <$> t.substituteGlyphIDs.get k else return none

/-- The glyphs that take the place of one (`gsub#lookup-type-2-subtable-multiple-substitution`). A sequence without glyphs is forbidden, and
no way to take a glyph away (`gsub#lookup-type-2-subtable-multiple-substitution/11,12`): it does nothing here.
[`gsub#lookup-type-2-subtable-multiple-substitution/1,5,6,8-10`, `gsub#overview/19`, `gsub/GsubLookupType enumeration/1`] -/
def multiple (glyph : Nat) (deletes : Bool := false) : MultipleSubst → Read (Option (Array Nat))
  | .format1 t => do
    let some k := coverageIndex (← (← t.coverageOffset.get).ranges) glyph | return none
    let some s ← t.sequenceOffsets.linked? k | return none
    let glyphs ← s.substituteGlyphIDs.toArray
    return if glyphs.isEmpty && !deletes then none else some glyphs

/-- The value of a feature that leaves the choice among several glyphs to chance. -/
def byChance : Nat := 0xFFFFFFFF

/-- The next number by chance (`features_pt#tag-rand`): the page says that the choice is random, and not how. It is that of HarfBuzz, whose product has 32 bits (`docs/open-points.md`).
[`features_pt#tag-rand/8`] -/
def nextByChance (seed : Nat) : Nat := seed * 48271 % 2 ^ 32 % 2147483647

/-- One of the glyphs that can take the place of a glyph (`gsub#lookup-type-3-subtable-alternate-substitution`): the one whose number, from 1
on, is the value of the feature, or one by chance. With it comes the last number that chance gave.
[`features_ae#tag-aalt/18,19`, `features_ae#tag-cv01--cv99/55`, `features_ko#tag-nalt/11`, `features_ko#tag-ornm/12`, `features_pt#tag-rand/10`, `features_pt#tag-salt/12`,
`features_pt#tag-swsh/11`, `features_pt#tag-trad/10`, `gsub#lookup-type-3-subtable-alternate-substitution/1,3`, `gsub#overview/22,25`, `gsub/GsubLookupType enumeration/2`] -/
def alternate (glyph value seed : Nat) : AlternateSubst → Read (Option (Nat × Nat))
  | .format1 t => do
    let some k := coverageIndex (← (← t.coverageOffset.get).ranges) glyph | return none
    let some s ← t.alternateSetOffsets.linked? k | return none
    let (value, seed) := if value = byChance && s.glyphCount > 0 then (nextByChance seed % s.glyphCount + 1, nextByChance seed) else (value, seed)
    if 1 ≤ value ∧ value ≤ s.glyphCount then return some (← s.alternateGlyphIDs.get (value - 1), seed) else return none

/-- Whether one of two marks can't carry the other: they are on different components, or one is on a component and the other behind the ligature. A mark that is a ligature itself carries every one. -/
def Item.isApartFrom (x y : Item) : Bool :=
  if x.ligature = y.ligature then x.ligature ≠ 0 && x.component ≠ y.component
  else !(x.ligature ≠ 0 && x.component = 0 || y.ligature ≠ 0 && y.component = 0)

/-- The first ligature of a glyph whose components follow it, with their places (`gsub#lookup-type-4-subtable-ligature-substitution`): the
order in the set says which one is preferred.
[`gsub#example-6-ligaturesubstformat1-subtable/11`, `gsub#lookup-type-4-subtable-ligature-substitution/1,6,8,12,15,16`, `gsub#overview/27`] -/
def ligature (v : View) (k : Nat) : LigatureSubst → Read (Option (Nat × List Nat))
  | .format1 t => do
    let some x := v.items[k]? | return none
    let some index := coverageIndex (← (← t.coverageOffset.get).ranges) x.glyph | return none
    let some set ← t.ligatureSetOffsets.linked? index | return none
    (← set.ligatureOffsets.toArray).foldlM (init := none) fun found l => do
      if found.isSome then return found
      let l ← l.get
      let rest := v.follow true (← tests l.componentGlyphIDs fun g => (· = g)) (k + 1)
      return (rest.filter (v.areTogether k)).map fun rest => (l.ligatureGlyph, k :: rest)

/-- A glyph with some before it and after it (`gsub#lookup-type-8-subtable-reverse-chained-contexts-single-substitution`): the glyphs before
it are given from the nearest one on, as those after it are (`gsub#lookup-type-8-subtable-reverse-chained-contexts-single-substitution/11`),
and there are as many others as the coverage table has glyphs
(`gsub#lookup-type-8-subtable-reverse-chained-contexts-single-substitution/19`).
[`gsub#example-10-reversechainsinglesubstformat1-subtable/6`, `gsub#lookup-type-8-subtable-reverse-chained-contexts-single-substitution/1,3,8,9,12-15`, `gsub#overview/38`,
`gsub/GsubLookupType enumeration/4`] -/
def reversed (v : View) (k : Nat) : ReverseChainSingleSubst → Read (Option Nat)
  | .format1 t => do
    let some x := v.items[k]? | return none
    let some index := coverageIndex (← (← t.coverageOffset.get).ranges) x.glyph | return none
    let before := (← coverages t.backtrackCoverageOffsets).map isOf
    let after := (← coverages t.lookaheadCoverageOffsets).map isOf
    if !v.precede before k || (v.follow false after (k + 1)).isNone then return none
    if index < t.substituteGlyphIDs.count then some <$> t.substituteGlyphIDs.get index else return none

/-- The subtable that an extension leads to, with the type that it has
(`gsub#lookup-type-7-subtable-substitution-subtable-extension/9`): the lookup is as one of this type. No extension leads to another one
(`gsub#lookup-type-7-subtable-substitution-subtable-extension/6`), and all of a lookup have one type
(`gsub#gsub-table-organization/22`, `gsub#lookup-type-7-subtable-substitution-subtable-extension/7`): one with another type than the first is
left out.
[`chapter2#lookup-table/6,11`, `gsub#gsub-table-organization/25`, `gsub#lookup-type-7-subtable-substitution-subtable-extension/1,8,10,11`, `gsub#overview/41`] -/
def subtables (l : Lookup) : Read (List LookupSubtable) := do
  let places := (← l.subtableOffsets.toArray).toList
  let mut found := []
  let mut type? := none
  for p in places do
    let some s ← orNone (some <$> p.read (LookupSubtable.read l.lookupType)) | continue
    match s with
    | .extension (.format1 e) =>
      if e.extensionLookupType = LookupType.substitutionExtension ∨ type?.any (· ≠ e.extensionLookupType) then continue
      type? := some e.extensionLookupType
      if let some s ← orNone (some <$> e.extensionOffset.read (LookupSubtable.read e.extensionLookupType)) then found := s :: found
    | s => found := s :: found
  return found.reverse

/-- A ligature takes the place of its first glyph, and its other components go away. Marks between them that the lookup passed over stay
behind it, each with the component that it was on, and so do the marks after the last one
(`gpos#lookup-type-5-subtable-mark-to-ligature-attachment-positioning/7`). With `Manner.countsLetters` the glyphs of one letter are one component, a ligature that the font gives another class has one, and a mark behind the last
component is counted only if it was on that one.
[`gpos#lookup-type-5-subtable-mark-to-ligature-attachment-positioning/6`, `gsub#overview/28,29`] -/
def join (d : Definitions) (b : Buffer) (glyph : Nat) (places : List Nat) (countsLetters : Bool := false) : Buffer := Id.run do
  let some first := places.head? | return b
  let b := b.merged first (places.getLast?.getD first)
  let some x := b.items[first]? | return b
  -- one glyph alone becomes another one, and nothing else changes: https://github.com/harfbuzz/harfbuzz/blob/ed51d202cfd0c29372d3ee056eb0dc715688a410/src/OT/Layout/GSUB/Ligature.hh#L106
  if countsLetters && places.length = 1 then return { b with items := b.items.set! first (Buffer.make d x glyph) }
  let areMarks (all : List Nat) : Bool := all.all fun k => b.items[k]?.any (·.class_ = Gdef.GlyphClass.markGlyph)
  -- a letter with marks of its own stays a letter
  let isLetter := countsLetters && x.class_ = Gdef.GlyphClass.baseGlyph && areMarks (places.drop 1)
  let isMark := isLetter || areMarks places
  let own := places.filterMap (b.items[·]?)
  let count (isFirst : Bool) (y : Item) : Nat :=
    if !countsLetters then y.components
    else if y.part ≥ 2 && !isFirst then 0
    else if y.isLigature && y.class_ = Gdef.GlyphClass.ligatureGlyph then y.components else 1
  let total := (own.zipIdx.map fun (y, k) => count (k = 0) y).foldl (· + ·) 0
  let made := { Buffer.make d x glyph with
    class_ := d.classOf glyph (areMarks places) (!isLetter), isMain := own.any (·.isMain)
    isLigature := true, isLetter := x.isLetter || !isMark, isSingle := isMark && (!x.isLigature || x.isSingle)
    ligature := if isMark then x.ligature else b.nextLigature, component := if isMark then x.component else 0
    part := if countsLetters || !isMark then 0 else x.part, components := if isMark then 1 else total, cluster := (own.map (·.cluster)).foldl min x.cluster, last := (own.map (·.last)).foldl max x.last }
  let mut out := b.items.extract 0 first
  out := out.push made
  -- how many components stand before the glyph that is looked at, and which one it is itself
  let mut before := 0
  let mut now := x
  let mut size := count true x
  -- whether all marks behind the last component so far were on it
  let mut goesOn := true
  let last := places.getLast?.getD first
  for k in [first + 1 : b.items.size] do
    let some y := b.items[k]? | continue
    if places.contains k then
      before := before + size
      now := y
      size := count false y
      continue
    let wasOn := y.ligature ≠ 0 && y.ligature = now.ligature && y.component ≠ 0
    if countsLetters && k > last && !(goesOn && wasOn && y.class_ = Gdef.GlyphClass.markGlyph) then
      goesOn := false
      out := out.push y
      continue
    -- what stands between the components is on one of them, for an engine that counts letters also where it is no mark
    let isOnIt := !isMark && (countsLetters && k < last || y.class_ = Gdef.GlyphClass.markGlyph &&
      (k < last || (b.items.extract (last + 1) k).all (·.class_ = Gdef.GlyphClass.markGlyph)))
    out := out.push <| if isOnIt then
      let component := before + if wasOn then min y.component size else size
      { y with ligature := b.nextLigature, component, part := if y.part = 0 then 0 else component + 1 }
      else y
  return { b with items := out, nextLigature := if isMark then b.nextLigature else b.nextLigature + 1 }

/-! ## Whole lookups -/

/-- A lookup as it is applied: its qualifiers and its subtables. -/
structure Step (α : Type) where
  flags : Flags
  subtables : List α
deriving Inhabited

/-- All lookups of `GSUB`, by their numbers. -/
def steps (lookups : Elems (Link Lookup)) : Read (Array (Step LookupSubtable)) := do
  (← lookups.toArray).mapM fun l => do
    let some l ← l.get? | return ⟨{}, []⟩
    return ⟨⟨l.lookupFlag, l.markFilteringSet⟩, ← subtables l⟩

/-- What a lookup did with the glyphs at one place: how many stand there now, and which ones after it are gone. -/
structure Edit where
  place : Nat
  made : Nat := 1
  gone : List Nat := []

/-- Where a glyph is after an edit. One can have become several, or none. -/
def Edit.move (e : Edit) (k : Nat) : List Nat :=
  if k = e.place then List.range' k e.made
  else if e.gone.contains k then []
  else [(if e.place < k then k + e.made - 1 else k) - (e.gone.filter (· < k)).length]

/-- What a lookup gives at a glyph: the text, what changed, and where the next glyph is. -/
structure Applied where
  text : Buffer
  edits : List Edit := []
  next : Nat

/-- What came of a sequence whose lookups are applied one after the other, each at a place of the sequence as the ones before it left it
(`gsub#lookup-type-5-subtable-contextual-substitution`, `chapter2#sequence-lookup-record`). The sequence was found before any of them, and
what they change does not count for that. The next glyph is the one behind the sequence; with `countsGlyphs` the end of that moves with every glyph that comes or goes, so that a ligature which took in more than the sequence is looked at once
more, as `apply_lookup` of HarfBuzz 15.2.0 has it (https://github.com/harfbuzz/harfbuzz/blob/ed51d202cfd0c29372d3ee056eb0dc715688a410/src/hb-ot-layout-gsubgpos.hh#L2857).
[`chapter2#chained-sequence-context-format-1-simple-glyph-contexts/16,27-29`, `chapter2#chained-sequence-context-format-2-class-based-glyph-contexts/25-27`,
`chapter2#chained-sequence-context-format-3-coverage-based-glyph-contexts/6-8`, `chapter2#common-formats-for-contextual-lookup-subtables/23,31,32`, `chapter2#lookup-table/38,39,73,76,80`,
`chapter2#sequence-context-format-1-simple-glyph-contexts/23-25`, `chapter2#sequence-context-format-2-class-based-glyph-contexts/28-30`,
`chapter2#sequence-context-format-3-coverage-based-glyph-contexts/5-7`, `gsub#example-8-contextual-substitution-format-2/10,12`, `gsub#example-9-contextual-substitution-format-3/3,8,9`,
`gsub#lookup-type-5-subtable-contextual-substitution/4,9-13`, `gsub#lookup-type-6-subtable-chained-contexts-substitution/4`] -/
def nested (apply : (lookup k : Nat) → Buffer → Read (Option Applied)) (places : List Nat) (b : Buffer) (lookups : List SequenceLookup) (countsGlyphs : Bool := false) :
    Read Applied := do
  let mut places := places
  let mut b := b
  let mut edits := []
  let mut stop := (places.getLast?.map (· + 1)).getD 0
  for l in lookups do
    let some k := places[l.sequenceIndex]? | continue
    let some r ← apply l.lookupListIndex k b | continue
    stop := stop + r.text.items.size - b.items.size
    b ← r.text.spend (r.edits.length * places.length)
    edits := edits ++ r.edits
    -- where the last glyph of the sequence went away, the next one of the text has its place
    places := r.edits.foldl (init := places) fun places e => places.flatMap e.move ++ if e.made = 0 && places.getLast? = some e.place then [e.place] else []
  return ⟨b, edits, if countsGlyphs then stop else (places.getLast?.map (· + 1)).getD 0⟩

/-- How deep lookups can start each other (spec 064, Annex G). -/
def mostNesting : Nat := 64

/-- A lookup of `GSUB` at one glyph, by the first subtable that fits. `value` is that of the feature for a glyph, 0 where it is off. Lookups
that a context starts are applied to the glyphs of its sequence, with their own qualifiers (`chapter2#lookup-table`).
[`chapter2#coverage-table/3`, `chapter2#lookup-table/25,26,30-33,44,74,81-83`, `chapter2#overview-1/23`, `gsub#lookup-type-5-subtable-contextual-substitution/7`,
`gsub/GsubLookupType enumeration/3`] -/
def substitute (d : Definitions) (all : Array (Step LookupSubtable)) (value : Item → Nat) (manner : Manner := {}) :
    (nesting : Nat) → (lookup k : Nat) → Buffer → Read (Option Applied)
  | 0, _, _, _ => .error (.limit "lookups inside of each other")
  | nesting + 1, lookup, k, b => do
    let some step := all[lookup]? | return none
    let some x := b.items[k]? | return none
    let v : View := { items := b.items, skips := step.flags.skips d, isOn := fun x => value x ≠ 0, manner, within? := if manner.isInside then some x.syllable else none }
    -- a text can grow with every lookup, and what is done with a longer one takes longer
    let b ← b.spend (1 + step.subtables.length + b.items.size / 32)
    let one (glyph : Nat) : Applied := ⟨{ b with items := b.items.set! k (Buffer.make d x glyph) }, [], k + 1⟩
    let context (rules : List Rule) : Read (Option Applied) := do
      let some (r, places) := rules.findSome? fun r => (v.places? r k).map (r, ·) | return none
      return some (← nested (substitute d all value manner nesting) places b r.lookups manner.deletes)
    let rec first : List LookupSubtable → Read (Option Applied)
      | [] => return none
      | s :: rest => do
        let found ← match s with
          | .single s => pure <| (← single x.glyph s).map one
          | .alternate s => pure <| (← alternate x.glyph (value x) b.seed s).map fun (glyph, seed) => let r := one glyph; { r with text := { r.text with seed } }
          | .reverseChaining s => if manner.lacksReverseInside && nesting + 1 < mostNesting then pure none else pure <| (← reversed v k s).map one
          | .multiple s => pure <| (← multiple x.glyph manner.deletes s).map fun glyphs =>
              -- the glyphs of a ligature have its components still, and those of a glyph that is on a component count by that one
              let isWhole := x.isLigature && !x.isSingle && (manner.countsLetters || x.class_ = Gdef.GlyphClass.ligatureGlyph)
              let x := if glyphs.size > 1 && x.class_ = Gdef.GlyphClass.ligatureGlyph then { x with class_ := Gdef.GlyphClass.baseGlyph } else x
              let made := glyphs.zipIdx.map fun (glyph, k) => { Buffer.make d x glyph with part := if isWhole then 0 else if glyphs.size ≤ 1 then x.part else if x.ligature ≠ 0 && x.component ≠ 0 then x.component + 1 else k + 1 }
              let items := if glyphs.isEmpty then b.around k else b.items
              ⟨{ b with items := items.extract 0 k ++ made ++ items.extract (k + 1) items.size }, [⟨k, glyphs.size, []⟩], k + glyphs.size⟩
          | .ligature s => pure <| (← ligature v k s).map fun (glyph, places) =>
              let last := places.getLast?.getD k
              ⟨join d b glyph places manner.countsLetters, [⟨k, 1, places.drop 1⟩], last + 1 - (places.length - 1)⟩
          | .contextual s => context (← rulesOf x.glyph s)
          | .chainedContexts s => context (← chainedRulesOf x.glyph s)
          | .extension _ => pure none
        if found.isSome then return found else first rest
    first step.subtables

/-- Whether a lookup goes over the text from its end to its start (`gsub#lookup-type-8-subtable-reverse-chained-contexts-single-substitution`).
[`gsub#lookup-type-8-subtable-reverse-chained-contexts-single-substitution/2`, `gsub#overview/39`] -/
def Step.isReverse (s : Step LookupSubtable) : Bool := s.subtables.any fun | .reverseChaining _ => true | _ => false

/-- A lookup over a whole text, from its first glyph to its last one, or for a reverse one the other way. A glyph that the lookup passes over
is none of its glyphs, so it does nothing there (`chapter2#lookup-table/60`); nor does it where its feature is off. A context goes on behind
its sequence and not behind the glyphs after it (`chapter2#common-formats-for-contextual-lookup-subtables`).
[`chapter2#lookup-table/15-18,23,24,27,53`, `gsub#gsub-table-organization/29,33-36`, `gsub#lookup-type-8-subtable-reverse-chained-contexts-single-substitution/16`] -/
def substituteAll (d : Definitions) (all : Array (Step LookupSubtable)) (value : Item → Nat) (lookup : Nat) (b : Buffer) (manner : Manner := {}) : Read Buffer := do
  let some step := all[lookup]? | return b
  let is (x : Item) : Bool := value x ≠ 0 && !step.flags.skips d x
  if step.isReverse then
    return ← (List.range b.items.size).reverse.foldlM (init := b) fun b k => do
      if b.items[k]?.any is then return (← substitute d all value manner mostNesting lookup k b).elim b (·.text) else return b
  go is b.work 0 b
where
  go (is : Item → Bool) : (left k : Nat) → Buffer → Read Buffer
    | 0, _, _ => .error (.limit "work for a text")
    | left + 1, k, b => do
      if k ≥ b.items.size then return b
      if !b.items[k]?.any is then return ← go is left (k + 1) b
      match ← substitute d all value manner mostNesting lookup k b with
      -- where a glyph went away the next one stands now
      | some r => go is left (if r.text.items.size < b.items.size then max r.next k else max r.next (k + 1)) r.text
      | none => go is left (k + 1) b

end Layout
end Fonts
