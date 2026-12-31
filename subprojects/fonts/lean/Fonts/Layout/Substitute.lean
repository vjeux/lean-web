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
deriving Inhabited

namespace Buffer

def spend (b : Buffer) (cost : Nat := 1) : Read Buffer :=
  if cost ≤ b.work then .ok { b with work := b.work - cost } else .error (.limit "work for a text")

/-- A glyph that takes the place of another one. Its class is that of the font, or without one what its characters say. -/
def make (d : Definitions) (x : Item) (glyph : Nat) (isLigature : Bool := false) : Item :=
  { x with glyph, isMade := true, veil := .seen, class_ := d.classOf glyph (x.class_ = Gdef.GlyphClass.markGlyph) isLigature }

end Buffer

/-- One glyph for another one (`gsub#lookup-type-1-subtable-single-substitution`): a number that is added, modulo 65536, or the glyph at the
coverage index in an array that has as many as the coverage table (`gsub#lookup-type-1-subtable-single-substitution:1`,
`gsub#example-3-singlesubstformat2-subtable:1`). A glyph without one keeps its own. -/
def single (glyph : Nat) : SingleSubst → Read (Option Nat)
  | .format1 t => do
    let covered := coverageIndex (← (← t.coverageOffset.get).ranges) glyph
    return covered.map fun _ => ((glyph + t.deltaGlyphID) % 0x10000).toNat
  | .format2 t => do
    let some k := coverageIndex (← (← t.coverageOffset.get).ranges) glyph | return none
    if k < t.substituteGlyphIDs.count then some <$> t.substituteGlyphIDs.get k else return none

/-- The glyphs that take the place of one (`gsub#lookup-type-2-subtable-multiple-substitution`). A sequence without glyphs is forbidden, and
no way to take a glyph away (`gsub#lookup-type-2-subtable-multiple-substitution:1,2`): it does nothing here. -/
def multiple (glyph : Nat) (deletes : Bool := false) : MultipleSubst → Read (Option (Array Nat))
  | .format1 t => do
    let some k := coverageIndex (← (← t.coverageOffset.get).ranges) glyph | return none
    let some s ← t.sequenceOffsets.linked? k | return none
    let glyphs ← s.substituteGlyphIDs.toArray
    return if glyphs.isEmpty && !deletes then none else some glyphs

/-- The value of a feature that leaves the choice among several glyphs to chance. -/
def byChance : Nat := 0xFFFFFFFF

/-- The next number by chance (`features_pt#tag-rand`): the page says that the choice is random, and not how. It is that of HarfBuzz, whose product has 32 bits (`docs/open-points.md`). -/
def nextByChance (seed : Nat) : Nat := seed * 48271 % 2 ^ 32 % 2147483647

/-- One of the glyphs that can take the place of a glyph (`gsub#lookup-type-3-subtable-alternate-substitution`): the one whose number, from 1
on, is the value of the feature, or one by chance. With it comes the last number that chance gave. -/
def alternate (glyph value seed : Nat) : AlternateSubst → Read (Option (Nat × Nat))
  | .format1 t => do
    let some k := coverageIndex (← (← t.coverageOffset.get).ranges) glyph | return none
    let some s ← t.alternateSetOffsets.linked? k | return none
    let (value, seed) := if value = byChance && s.glyphCount > 0 then (nextByChance seed % s.glyphCount + 1, nextByChance seed) else (value, seed)
    if 1 ≤ value ∧ value ≤ s.glyphCount then return some (← s.alternateGlyphIDs.get (value - 1), seed) else return none

/-- Whether two marks are on different components of one ligature. -/
def Item.isApartFrom (x y : Item) : Bool := x.ligature ≠ 0 && x.ligature = y.ligature && x.component ≠ 0 && y.component ≠ 0 && x.component ≠ y.component

/-- The first ligature of a glyph whose components follow it, with their places (`gsub#lookup-type-4-subtable-ligature-substitution`): the
order in the set says which one is preferred. -/
def ligature (v : View) (k : Nat) : LigatureSubst → Read (Option (Nat × List Nat))
  | .format1 t => do
    let some x := v.items[k]? | return none
    let some index := coverageIndex (← (← t.coverageOffset.get).ranges) x.glyph | return none
    let some set ← t.ligatureSetOffsets.linked? index | return none
    (← set.ligatureOffsets.toArray).foldlM (init := none) fun found l => do
      if found.isSome then return found
      let l ← l.get
      let rest := v.follow true (← tests l.componentGlyphIDs fun g => (· = g)) (k + 1)
      let areTogether (rest : List Nat) : Bool := !v.manner.keepsComponents || rest.all fun j => v.items[j]?.any fun y => !x.isApartFrom y
      return (rest.filter areTogether).map fun rest => (l.ligatureGlyph, k :: rest)

/-- A glyph with some before it and after it (`gsub#lookup-type-8-subtable-reverse-chained-contexts-single-substitution`): the glyphs before
it are given from the nearest one on, as those after it are (`gsub#lookup-type-8-subtable-reverse-chained-contexts-single-substitution:1`),
and there are as many others as the coverage table has glyphs
(`gsub#lookup-type-8-subtable-reverse-chained-contexts-single-substitution:2`). -/
def reversed (v : View) (k : Nat) : ReverseChainSingleSubst → Read (Option Nat)
  | .format1 t => do
    let some x := v.items[k]? | return none
    let some index := coverageIndex (← (← t.coverageOffset.get).ranges) x.glyph | return none
    let before := (← coverages t.backtrackCoverageOffsets).map isOf
    let after := (← coverages t.lookaheadCoverageOffsets).map isOf
    if !v.precede before k || (v.follow false after (k + 1)).isNone then return none
    if index < t.substituteGlyphIDs.count then some <$> t.substituteGlyphIDs.get index else return none

/-- The subtable that an extension leads to, with the type that it has
(`gsub#lookup-type-7-subtable-substitution-subtable-extension:3`): the lookup is as one of this type. No extension leads to another one
(`gsub#lookup-type-7-subtable-substitution-subtable-extension:1`), and all of a lookup have one type
(`gsub#gsub-table-organization:3`, `gsub#lookup-type-7-subtable-substitution-subtable-extension:2`): one with another type than the first is
left out. -/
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
(`gpos#lookup-type-5-subtable-mark-to-ligature-attachment-positioning:1`). -/
def join (d : Definitions) (b : Buffer) (glyph : Nat) (places : List Nat) : Buffer := Id.run do
  let some first := places.head? | return b
  let some x := b.items[first]? | return b
  let isMark := places.all fun k => b.items[k]?.any (·.class_ = Gdef.GlyphClass.markGlyph)
  let own := places.filterMap (b.items[·]?)
  let total := (own.map (·.components)).foldl (· + ·) 0
  let made := { Buffer.make d x glyph true with
    isLigature := true, isMain := own.any (·.isMain)
    ligature := if isMark then x.ligature else b.nextLigature, component := if isMark then x.component else 0
    components := if isMark then 1 else total, cluster := (own.map (·.cluster)).foldl min x.cluster, last := (own.map (·.last)).foldl max x.last }
  let mut out := b.items.extract 0 first
  out := out.push made
  -- how many components stand before the glyph that is looked at, and which one it is itself
  let mut before := 0
  let mut now := x
  let last := places.getLast?.getD first
  for k in [first + 1 : b.items.size] do
    let some y := b.items[k]? | continue
    if places.contains k then
      before := before + now.components
      now := y
      continue
    let isOnIt := y.class_ = Gdef.GlyphClass.markGlyph && !isMark &&
      (k < last || (b.items.extract (last + 1) k).all (·.class_ = Gdef.GlyphClass.markGlyph))
    out := out.push <| if isOnIt then
      let part := if y.ligature ≠ 0 ∧ y.ligature = now.ligature ∧ y.component ≠ 0 then min y.component now.components else now.components
      { y with ligature := b.nextLigature, component := before + part }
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
  else [k + (if e.place < k then e.made - 1 else 0) - (e.gone.filter (· < k)).length]

/-- What a lookup gives at a glyph: the text, what changed, and where the next glyph is. -/
structure Applied where
  text : Buffer
  edits : List Edit := []
  next : Nat

/-- What came of a sequence whose lookups are applied one after the other, each at a place of the sequence as the ones before it left it
(`gsub#lookup-type-5-subtable-contextual-substitution`, `chapter2#sequence-lookup-record`). The sequence was found before any of them, and
what they change does not count for that. -/
def nested (apply : (lookup k : Nat) → Buffer → Read (Option Applied)) (places : List Nat) (b : Buffer) (lookups : List SequenceLookup) :
    Read Applied := do
  let mut places := places
  let mut b := b
  let mut edits := []
  for l in lookups do
    let some k := places[l.sequenceIndex]? | continue
    let some r ← apply l.lookupListIndex k b | continue
    b ← r.text.spend (r.edits.length * places.length)
    edits := edits ++ r.edits
    places := r.edits.foldl (init := places) fun places e => places.flatMap e.move
  return ⟨b, edits, (places.getLast?.map (· + 1)).getD 0⟩

/-- A lookup of `GSUB` at one glyph, by the first subtable that fits. `value` is that of the feature for a glyph, 0 where it is off. Lookups
that a context starts are applied to the glyphs of its sequence, with their own qualifiers (`chapter2#lookup-table`). -/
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
      return some (← nested (substitute d all value manner nesting) places b r.lookups)
    let rec first : List LookupSubtable → Read (Option Applied)
      | [] => return none
      | s :: rest => do
        let found ← match s with
          | .single s => pure <| (← single x.glyph s).map one
          | .alternate s => pure <| (← alternate x.glyph (value x) b.seed s).map fun (glyph, seed) => let r := one glyph; { r with text := { r.text with seed } }
          | .reverseChaining s => pure <| (← reversed v k s).map one
          | .multiple s => pure <| (← multiple x.glyph manner.deletes s).map fun glyphs =>
              let made := glyphs.zipIdx.map fun (glyph, k) => { Buffer.make d x glyph with part := if glyphs.size > 1 then k + 1 else x.part }
              ⟨{ b with items := b.items.extract 0 k ++ made ++ b.items.extract (k + 1) b.items.size }, [⟨k, glyphs.size, []⟩], k + glyphs.size⟩
          | .ligature s => pure <| (← ligature v k s).map fun (glyph, places) =>
              let last := places.getLast?.getD k
              ⟨join d b glyph places, [⟨k, 1, places.drop 1⟩], last + 1 - (places.length - 1)⟩
          | .contextual s => context (← rulesOf x.glyph s)
          | .chainedContexts s => context (← chainedRulesOf x.glyph s)
          | .extension _ => pure none
        if found.isSome then return found else first rest
    first step.subtables

/-- Whether a lookup goes over the text from its end to its start (`gsub#lookup-type-8-subtable-reverse-chained-contexts-single-substitution`). -/
def Step.isReverse (s : Step LookupSubtable) : Bool := s.subtables.any fun | .reverseChaining _ => true | _ => false

/-- How deep lookups can start each other (spec 064, Annex G). -/
def mostNesting : Nat := 64

/-- A lookup over a whole text, from its first glyph to its last one, or for a reverse one the other way. A glyph that the lookup passes over
is none of its glyphs, so it does nothing there (`chapter2#lookup-table:3`); nor does it where its feature is off. A context goes on behind
its sequence and not behind the glyphs after it (`chapter2#common-formats-for-contextual-lookup-subtables`). -/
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
      | some r => go is left (max r.next (k + 1)) r.text
      | none => go is left (k + 1) b

end Layout
end Fonts
