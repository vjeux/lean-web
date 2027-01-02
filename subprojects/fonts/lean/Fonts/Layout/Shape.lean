import Fonts.Layout.Characters
import Fonts.Layout.Lines
import Fonts.Layout.Features
import Fonts.Layout.Languages
import Fonts.Layout.Profile
import Fonts.Script.Presentation
import Fonts.Script.Universal
import Fonts.Script.Khmer
import Fonts.Script.Indic
import Fonts.Variations.Metrics
import Fonts.Metrics
import Fonts.Table.Kern
import Fonts.Glyph
import Unicode.Text

/-!
# From a text to its glyphs

The steps of the page `ttochap1` (`ttochap1#text-processing-with-opentype-layout`), for a text that has one font, one size, one script, one
language and one direction: characters become glyphs by `cmap`, `GSUB` puts others in their place, and `GPOS` puts them somewhere. Every
glyph knows the characters that it stands for. What comes after is the client's: to break lines, to justify them (`Fonts.Jstf.justify`), to
align baselines (`Fonts.Base.Baselines.shift`), and to draw.

A text with several instances of a variable font is several texts (`ttochap1#opentype-layout-and-font-variations/15`): the instance is that of
the font.
-/

namespace Fonts

open Layout Unicode

/-- The model of a script by the tag that is used for it. -/
inductive Shaper where
  | standard | arabic | syriac | hebrew | thaana | thai | lao | hangul | khmer | myanmar | sinhala | tibetan | buginese | javanese
  | indic (script : String)
  | universal
deriving DecidableEq, Repr, Inhabited

/-- The name of a model, by which an engine's profile says what is different for it. -/
def Shaper.name : Shaper → String
  | .standard => "standard" | .arabic => "arabic" | .syriac => "syriac" | .hebrew => "hebrew" | .thaana => "thaana" | .thai => "thai" | .lao => "lao" | .hangul => "hangul" | .khmer => "khmer"
  | .myanmar => "myanmar" | .sinhala => "sinhala" | .tibetan => "tibetan" | .buginese => "buginese" | .javanese => "javanese" | .indic _ => "indic" | .universal => "universal"

/-- The scripts whose pages have other tags than those of ISO 15924 in small letters, the newest one first. The pages are about the first
ones; the others are for fonts with older rules, which no page describes, and the same model is used for them. The notation of mathematics has the tag that `MATH` names
(`math#opentype-layout-tags-used-with-the-math-table`).
`script-myanmar#appendix-writing-system-and-language-tags/5` asks for the first one. Odia has only one: "the script tag “orya” is never used"
(`script-oriya#appendix-a-writing-system-tags`). -/
def Script.scriptTags : List (String × List String) := [
  ("deva", ["dev2", "deva"]), ("beng", ["bng2", "beng"]), ("guru", ["gur2", "guru"]), ("gujr", ["gjr2", "gujr"]), ("orya", ["ory2"]),
  ("taml", ["tml2", "taml"]), ("telu", ["tel2", "telu"]), ("knda", ["knd2", "knda"]), ("mlym", ["mlm2", "mlym"]), ("mymr", ["mym2", "mymr"]),
  ("hira", ["kana"]), ("hrkt", ["kana"]), ("laoo", ["lao "]), ("yiii", ["yi  "]), ("nkoo", ["nko "]), ("vaii", ["vai "]), ("zmth", ["math"])]

/-- The tags under which a font can have a script, by its name in ISO 15924.
[`math#opentype-layout-tags-used-with-the-math-table/4,5`, `script-bengali#appendix-a-writing-system-tags/9`, `script-devanagari#appendix-a-writing-system-tags/9`,
`script-gujarati#appendix-a-writing-system-tags/8`, `script-gurmukhi#appendix-a-writing-system-tags/8`, `script-kannada#appendix-a-writing-system-tags/8`,
`script-malayalam#appendix-a-writing-system-tags/8`, `script-oriya#appendix-a-writing-system-tags/8-10`, `script-tamil#appendix-a-writing-system-tags/9`,
`script-telugu#appendix-a-writing-system-tags/8`, `scripttags#/14,15`] -/
def scriptTagsOf (script : String) : List Tag :=
  let own := script.toLower
  ((Script.scriptTags.find? (·.1 = own)).elim [own] (·.2)).map Tag.of

/-- The model for a script: that of its own page if there is one, the Universal engine for the scripts that its page lists
(`script-use#writing-system-and-language-tags`), and the standard one for all others (`script-standard#shaping-engine`). Four scripts have both a
page and a place in that list, and each of the four pages sends its reader on to the Universal engine: Buginese (`script-buginese#/5`), Javanese
(`script-javanese#introduction/8`), Sinhala (`script-sinhala#/5`) and Tibetan (`script-tibetan#introduction/9`). What these pages describe
is how the scripts were shaped before, and a client that wants that asks for it with `isOlder`.
[`script-buginese#/4`, `script-javanese#introduction/7`, `script-sinhala#/4`, `script-tibetan#introduction/8`] -/
def Script.modelOf (script : String) (isOlder : Bool := false) : Shaper :=
  let own := script.toLower
  match isOlder, own with
  | true, "bugi" => .buginese | true, "java" => .javanese | true, "sinh" => .sinhala | true, "tibt" => .tibetan
  | _, "arab" => .arabic | _, "syrc" => .syriac | _, "hebr" => .hebrew | _, "thaa" => .thaana | _, "thai" => .thai | _, "laoo" => .lao
  | _, "hang" | _, "jamo" => .hangul | _, "khmr" => .khmer | _, "mymr" => .myanmar
  | _, _ =>
    if Script.Indic.scripts.any (·.1 = own) then .indic own
    else if Scripts.Use.languages.any fun (tag, _, _) => (scriptTagsOf own).contains (Tag.of tag) then .universal
    else .standard

/-- The choices of an engine for one model: those that depend on it are made here. -/
def Layout.Profile.of (p : Profile) (shaper : Shaper) : Profile := { p with composition := p.compositions shaper.name, composesExcluded := p.excluded shaper.name, staysWhole := (p.whole shaper.name).contains }

/-- The tags under which a font is asked for a script: newer ones than OpenType registers, its own, and those that stand for any script. -/
def Layout.Profile.tagsOf (p : Profile) (own : List Tag) (script : String) : List Tag :=
  (p.newerTags.find? (·.1 = script.toLower)).toList.map (fun (_, tag) => Tag.of tag) ++ own ++ (p.olderTags.filter (·.1 = script.toLower)).map (fun (_, tag) => Tag.of tag) ++ (if p.otherTags.isEmpty then [] else ("DFLT" :: p.otherTags).map Tag.of)

/-- The model for a script in a font that has it under a tag: a newer tag is for the Universal engine, and one for any script for the standard model. A font that has none of the tags leaves the model as it is. -/
def Layout.Profile.modelOf (p : Profile) (script : String) (own : Shaper) (found? : Option Common.ScriptRecord) : Shaper :=
  match found? with
  | none => own
  | some r =>
    if p.newerTags.any fun (_, tag) => Tag.of tag = r.scriptTag then .universal
    else if ["DFLT", "latn"].any (Tag.of · = r.scriptTag) && p.needsOwnTag.contains own.name && script.toLower ≠ "arab" then .standard
    else own

/-- Scripts whose letters connect, in which `cpsp` is not used (`features_ae#tag-cpsp/13`): none of them has capitals but Adlam. -/
def connecting : List String := Script.joiningScripts.map (·.toLower)

/-- What a text is laid out with. -/
structure TextOptions where
  /-- The script by its name in ISO 15924, `Latn`, and the language by its tag of BCP 47, `de-AT`, or by one of OpenType's own, `DEU `. -/
  script : String := "Latn"
  language : String := ""
  direction : Direction := .leftToRight
  /-- What the user asks of features: each with its value, 0 for none. -/
  features : List (String × Nat) := []
  /-- The same for a part of the text: from a character to before another one. -/
  parts : List (Nat × Nat × String × Nat) := []
  /-- Pixels per em, for corrections of sizes, and nothing for a text that has no size. -/
  size? : Option Nat := none
  /-- The size in points, and the number of a track, -1, 0 and 1 for tight, normal and loose text, for the space that Apple's `trak` has between glyphs. -/
  points? : Option Rat := none
  track : Rat := 0
  /-- Whether the client turns glyphs in vertical text, and spaces text of East Asia itself. -/
  turnsGlyphs : Bool := true
  spacesCjk : Bool := false
  /-- The characters right before and right behind the text, in its order: letters of one word can be two texts. An engine looks at so many of them (`Layout.Profile.mostAround`). -/
  before : List Nat := []
  after : List Nat := []
  /-- Whether the text is the beginning of a paragraph, for an engine that asks for it (`Layout.Profile.hasCircleAtStart`). -/
  isAtStart : Bool := false
  /-- Whether the text begins or ends a line whose ends are to stand in one line with those of others (`features_ko#tag-lfbd`, `features_pt#tag-rtbd`). -/
  startsLine : Bool := false
  endsLine : Bool := false
  /-- Whether characters that nobody sees leave the line, or stay in it as a space without a width: that is for an application to choose (`script-buginese#terms`, "Format controls"). -/
  removesInvisible : Bool := false
  /-- Whether they stay as what the font has for them, with the widths of their glyphs. -/
  keepsInvisible : Bool := false
  /-- Whether Buginese, Javanese, Sinhala and Tibetan are shaped as their own pages have it, and not with the Universal engine (`Script.modelOf`). -/
  isOlder : Bool := false
  /-- How glyphs tell which characters they stand for (spec 064 FR16). -/
  clusters : Clusters := {}
  /-- What the engine does that OpenType leaves to it. -/
  profile : Profile := {}
  /-- What can be done at most (spec 064, Annex G). -/
  mostWork : Nat := 1000000
deriving Inhabited

/-- A glyph of a text and its place. -/
structure PlacedGlyph where
  glyph : Nat
  /-- The first character that it stands for, as its number in the text. -/
  cluster : Nat
  /-- Where its origin is, and how far the pen goes on, in design units. -/
  x : Rat
  y : Rat
  advance : Rat
deriving Repr, DecidableEq, Inhabited

namespace Shaping

/-- The advance of a glyph at an instance: that of the font's table, with what `HVAR` or `VVAR` says that it changes by, or without these what
the phantom points of its outline do (`gvar#processing-the-gvar-table`).
[`cff2#comparison-of-cff2-variations-with-gvar-variations/4,5`, `cff2#gvar-table/3`, `cff2#hmtx-and-hvar-tables/2`, `cff2#overview-1/17`, `cff2#vmtx-and-vvar-tables/2`,
`gvar#introduction/16`, `gvar#point-numbers-and-processing-for-composite-glyphs/25`, `hmtx#/5,13,15`, `hvar#/8`, `hvar#processing/1,2,4`, `vvar#/9`] -/
def advance (f : Font) (instance_ : Coordinates) (metrics : Metrics) (variations? : Option MetricsVariations) (outlines? : Option Outlines)
    (isVertical : Bool) (glyph : Nat) : Read Rat := do
  let own : Rat := (← metrics.get glyph).advance
  if instance_.all (· = 0) then return own
  match variations? with
  | some v =>
    let (outer, inner) ← v.advanceRow glyph
    return own + (← v.store.delta outer inner instance_)
  | none => match outlines? with
    | some (.trueType s) =>
      let (g, _) ← s.glyph Fonts.mostNesting [] glyph Fonts.mostWork
      let (a, b) := if isVertical then (g.phantoms[2]!, g.phantoms[3]!) else (g.phantoms[0]!, g.phantoms[1]!)
      return if isVertical then a.2 - b.2 else b.1 - a.1
    | _ => let _ := f; return own

/-- A text with its last character first, and each letter still in front of its marks: every character with its place. -/
def turned (db : Database) (text : List Nat) : List (Nat × Nat) :=
  let starts := graphemes db text.toArray
  let groups := (text.zipIdx.map fun (c, k) => (starts.getD k k, k, c)).foldl (init := ([] : List (Nat × List (Nat × Nat)))) fun groups (start, k, c) => match groups with
    | (own, part) :: rest => if own = start then (own, (k, c) :: part) :: rest else (start, [(k, c)]) :: groups
    | [] => [(start, [(k, c)])]
  groups.flatMap fun (_, part) => part.reverse

/-- What `GSUB` has for the text. -/
def substitutions (f : Font) (d : Definitions) (instance_ : Coordinates) (scripts languages : List Tag) : Read Script.Substitutions := do
  let some (_, h) ← f.known? (.of "GSUB") Gsub.Header.read | return { definitions := d }
  let some scriptList ← h.scriptListOffset.get? | return { definitions := d }
  let some features ← h.featureListOffset.get? | return { definitions := d }
  let some lookups ← h.lookupListOffset.get? | return { definitions := d }
  let variations? ← match h.featureVariationsOffset with
    | some l => l.get?
    | none => pure none
  let choices : Choices := { scripts := scriptList, features, variations? }
  return { definitions := d, steps := ← steps lookups.lookupOffsets, choices? := some choices, language := ← choices.language scripts languages,
           replaced := ← choices.replaced instance_ instance_.size }

/-- What `GPOS` has for the text. -/
structure Positions where
  steps : Array (Step Gpos.LookupSubtable) := #[]
  choices? : Option Choices := none
  language : Language := {}
  replaced : List (Nat × Common.Feature) := []
deriving Inhabited

def positions (f : Font) (instance_ : Coordinates) (scripts languages : List Tag) : Read Positions := do
  let some (_, h) ← f.known? (.of "GPOS") Gpos.Header.read | return {}
  let some scriptList ← h.scriptListOffset.get? | return {}
  let some features ← h.featureListOffset.get? | return {}
  let some lookups ← h.lookupListOffset.get? | return {}
  let variations? ← match h.featureVariationsOffset with
    | some l => l.get?
    | none => pure none
  let choices : Choices := { scripts := scriptList, features, variations? }
  return { steps := ← positionSteps lookups.lookupOffsets, choices? := some choices, language := ← choices.language scripts languages,
           replaced := ← choices.replaced instance_ instance_.size }

/-- The tags of the features that a text has in one of the tables. -/
def tagsOf (choices? : Option Choices) (l : Language) : Read (List String) := do
  match choices? with
  | some c => return (← c.tags l).map (·.toString)
  | none => return []

/-- Mirrored characters in text from right to left (`ttochap1#left-to-right-and-right-to-left-text`): each one that has a pair in OpenType's own list (`ompl#`), which is that of Unicode 5.1 and
never changes, and whose pair the font has, has the glyph of that. Later ones are for `rtlm`.
[`ttochap1#left-to-right-and-right-to-left-text/8`] -/
def mirrored (mirrorOf? : Nat → Option Nat) (m : Cmap.Mapping) (d : Definitions) (items : List Item) : Read (List Item) :=
  items.mapM fun x => match mirrorOf? x.char with
    | some c => do
      let glyph ← m.glyph c
      return if glyph = 0 then x else { x with char := c, glyph, class_ := d.classOf glyph false false }
    | none => return x

/-- The glyphs that a feature of `GPOS` changes by themselves or as the first one of a pair, as "an application can scan the coverage tables" of its lookups (`features_ko#tag-kern/29`,
`features_uz#tag-vkrn/28`).
[`features_ko#tag-kern/31`, `features_uz#tag-vkrn/30`] -/
def coveredBy (pos : Positions) (tag : String) : Read Common.Ranges := do
  let some c := pos.choices? | return []
  let lookups ← c.lookups pos.language pos.replaced fun own => own = some (Tag.of tag)
  let ranges ← lookups.flatMapM fun (k, _) => match pos.steps[k]? with
    | some step => step.subtables.flatMapM fun
      | .single (.format1 t) => do (← t.coverageOffset.get).ranges
      | .single (.format2 t) => do (← t.coverageOffset.get).ranges
      | .pair (.format1 t) => do (← t.coverageOffset.get).ranges
      | .pair (.format2 t) => do (← t.coverageOffset.get).ranges
      | _ => return []
    | none => return []
  return ranges

/-- The model of a script with what it needs of the font. -/
def model (db : Database) (p : Profile) (glyphOf : Nat → Option Nat) (isVertical : Bool) (script : String) (isOld : Bool) (before after : List Nat) (hasWidth : Nat → Bool) : Shaper → Script.Model
  | .standard => Script.standard
  | .arabic => Script.arabic db { p.joining script with before, after }
  | .syriac => Script.syriac db { p.joining script with before, after } p.stretchesInFront
  | .hebrew => Script.hebrew db
  | .thaana => Script.thaana
  | .thai => Script.thai db glyphOf p.amPasses p.splitsAllAm
  | .lao => Script.lao db glyphOf
  | .hangul => Script.hangul glyphOf p.offForJamo p.hasSingleJamo (if p.hasHangulTones then some hasWidth else none)
  | .khmer => Script.Khmer.model glyphOf p.hasAllKhmerForms p.isLastKhmerFirst p.hasOneRo
  | .myanmar => Script.Myanmar.model db
  | .sinhala => Script.Sinhala.model db glyphOf
  | .tibetan => Script.Tibetan.model db
  | .buginese => Script.Buginese.model db
  | .javanese => Script.Javanese.model db
  | .indic script => match Script.Indic.scripts.find? (·.1 = script) with
    | some (_, i) => Script.Indic.model db glyphOf { p.indic script i with isOld, before? := before.getLast? }
    | none => Script.standard
  | .universal => Script.Universal.model db glyphOf isVertical (p.joins? script) { p.joining script with before, after }

/-- A glyph of a line with where the pen is before it. -/
structure Inked where
  item : Item
  pen : Rat
  placed : PlacedGlyph

/-- The third step of a mark that encloses a word (`features_pt#tag-stch/20`, `script-syriac#stretching-glyph-decomposition`): its parts are
spread from the start of the word to its end, those with an even number as often as they fill the space (`Layout.stretch`). `line` has the
glyphs as they follow each other in the text, and `widthOf` the width that the font has for one. Across the line a part stays where `GPOS` put
it. A part with a width of its own at the start or the end makes the word longer, and one that is a mark is above it. -/
def stretched (widthOf : Nat → Read Rat) (isVertical isBackward : Bool) (line : List Inked) : Read (List Inked) := go line.length line
where
  go : Nat → List Inked → Read (List Inked)
    | 0, line => return line
    | _, [] => return []
    | fuel + 1, x :: rest => do
      if !(x.item.classes.contains "stch" && x.item.place = 1) then return x :: (← go fuel rest)
      let inside := rest.takeWhile fun y => !y.item.classes.contains "last"
      let some last := rest[inside.length]? | return x :: rest
      let all := x :: inside ++ [last]
      let parts := all.filter fun y => y.item.classes.contains "stch" || y.item.classes.contains "last"
      let word := all.filter fun y => !(y.item.classes.contains "stch" || y.item.classes.contains "last")
      let start := (all.map (·.pen)).foldl min x.pen
      let stop := (all.map fun y => y.pen + y.placed.advance).foldl max x.pen
      let widths ← parts.mapM fun y => widthOf y.item.glyph
      let made := (stretch widths (stop - start)).filterMap fun (k, at_) => do
        let y ← parts[k]?
        let along := if isBackward then stop - at_ - widths.getD k 0 else start + at_
        return { y with placed := if isVertical then { y.placed with y := -along } else { y.placed with x := along } }
      let isEnd (y : Inked) : Bool := y.item.classes.contains "last"
      return made.filter (!isEnd ·) ++ word ++ made.filter isEnd ++ (← go fuel (rest.drop (inside.length + 1)))

/-- A line without some of its glyphs. The glyphs before one that goes, with their one number, get its number if that is lower, so that no character is without a glyph; with `isMonotone` one at the start of the
line gives it to what follows. -/
def withoutThose {α : Type} (isGone : α → Bool) (number : α → Nat) (set : α → Nat → α) (isMonotone : Bool) (line : List α) : List α := go line none []
where
  -- what is done are blocks of glyphs with one number, the last one first, whose number can still change for all of them at once. `first?` is for the start of the line: the number of the glyphs that come next, and the one that they get
  put (x : α) (n : Nat) : List (Nat × List (List α)) → List (Nat × List (List α))
    | (m, own :: more) :: rest => if m = n then (m, (x :: own) :: more) :: rest else (n, [[x]]) :: (m, own :: more) :: rest
    | rest => (n, [[x]]) :: rest
  lower (n : Nat) : List (Nat × List (List α)) → List (Nat × List (List α))
    | (_, own) :: (m, others) :: rest => if m = n then (n, own ++ others) :: rest else (n, own) :: (m, others) :: rest
    | (_, own) :: [] => [(n, own)]
    | [] => []
  go : List α → (first? : Option (Nat × Nat)) → (done : List (Nat × List (List α))) → List α
    | [], _, done => done.foldl (init := []) fun line (n, blocks) => blocks.foldl (init := line) fun line own => own.foldl (init := line) fun line x => set x n :: line
    | x :: rest, first?, done =>
      let first? := first?.filter (·.1 = number x)
      let n := (first?.map (·.2)).getD (number x)
      let after? := rest.head?.map fun z => if first?.any (·.1 = number z) then n else number z
      if !isGone x then go rest first? (put x n done)
      else match done, after? with
        | (last, _) :: _, _ => go rest first? (if n < last && after? ≠ some n then lower n done else done)
        | [], some z => go rest (if isMonotone then some ((rest.head?.map number).getD 0, min z n) else first?) []
        | [], none => []

/-- What a mark is stretched over by an engine that leaves its parts in front: all that follows but letters with two cases, punctuation, spaces and controls. -/
def isOfWord (db : Database) (x : Item) : Bool := match db.generalCategory x.char with
  | .Cn | .Co | .Lm | .Lo | .Mc | .Me | .Mn | .Nd | .Nl | .No | .Sc | .Sk | .Sm | .So => true
  | _ => false

/-- The same as `stretched` with all parts in front of the word (`Layout.Profile.stretchesInFront`): the odd ones once, and the even ones as often as they fill what is left, all of them the same number of times
and over each other by the same width. Parts that are wider than the word stand in the middle over it, and they add nothing to the line. -/
def stretchedInFront (widthOf : Nat → Read Rat) (isBackward : Bool) (isWord : Item → Bool) (line : List Inked) : Read (List Inked) := go line.length line
where
  sum (all : List Rat) : Rat := all.foldl (· + ·) 0
  go : Nat → List Inked → Read (List Inked)
    | 0, line => return line
    | _, [] => return []
    | fuel + 1, x :: rest => do
      let isPart (y : Inked) : Bool := y.item.classes.contains "stch"
      if !(isPart x && x.item.place = 1) then return x :: (← go fuel rest)
      let more := rest.takeWhile fun y => isPart y && y.item.place > 1
      let parts ← (x :: more).mapM fun y => return (y, ← widthOf y.item.glyph)
      let rest := rest.drop more.length
      let width := sum ((rest.takeWhile (isWord ·.item)).map (·.placed.advance))
      let isFixed (y : Inked) : Bool := y.item.place % 2 = 1
      let fixed := sum ((parts.filter (isFixed ·.1)).map (·.2))
      let repeated := (parts.filter (!isFixed ·.1)).map (·.2)
      let left := width - fixed
      let copies := if sum repeated ≤ 0 || left ≤ sum repeated then 1 else (left / sum repeated).ceil.toNat
      -- whole units, and parts of one are cut off
      let over : Rat := if copies ≤ 1 then 0 else (((sum repeated * copies - left) / ((copies - 1) * repeated.length : Nat)).floor : Int)
      let total := fixed + sum repeated
      let start : Rat := if total > width then (((width - total) / 2).ceil : Int) else 0
      let (made, _) := parts.foldl (init := (([] : List Inked), start)) fun (made, at_) (y, w) =>
        let count := if isFixed y then 1 else copies
        let own := (List.range count).map fun (k : Nat) =>
          -- from left to right the second one stands right behind the first one, and the last one goes under what follows
          let along := at_ + (k : Rat) * w - (((if isBackward then k else k - 1) : Nat) : Rat) * over
          { y with placed := { y.placed with x := if isBackward then x.pen - along - w else x.pen + along, advance := 0 } }
        (made ++ own, at_ + (count : Rat) * w - ((count - 1 : Nat) : Rat) * over)
      return made ++ (← go fuel rest)

/-- The box around a glyph in an instance, or nothing for one without an outline.
[`glyf#glyph-headers/19`, `head#/13,31`, `hmtx#/19,31,36`] -/
def boxOf? (outlines? : Option Outlines) (glyph : Nat) : Option Box := do
  let points := (← (← outlines?).get glyph |>.toOption).points
  let some first := points[0]? | none
  return (points.foldl (init := ⟨first.x, first.y, first.x, first.y⟩) fun b p => ⟨min b.left p.x, min b.bottom p.y, max b.right p.x, max b.top p.y⟩)

/-- Where the pen of a vertical line stands above the origin of a glyph (`vmtx#`, `vorg#`), as an engine finds it: by `VORG` in a font with CFF outlines, by `vmtx` and the box of the glyph, and in a font
without both, where the box stands in the middle of a line of `hhea`, or its ascender for a glyph without a box.
[`vmtx#overview/11-16,18`, `vmtx#table-formats/2`, `vorg#/7-12`, `vorg#vertical-origin-table-format/4-6`] -/
def verticalOriginOf (f : Font) (outlines? : Option Outlines) (instance_ : Coordinates) (vertical? : Option Metrics) (glyph : Nat) : Read Rat := do
  let isTrueType := outlines?.any fun | .trueType _ => true | _ => false
  let vorg? ← if isTrueType then pure none else match ← f.known? (.of "VORG") Vorg.read with
    | some (_, t) => pure (some t)
    | none => pure none
  match vorg? with
  | some t =>
    let own := (← t.vertOriginYMetrics.toArray).toList.map fun r => (r.glyphIndex, r.vertOriginY)
    let changed ← match ← f.vvar? with
      | some v => match if instance_.all (· = 0) then none else v.origins? with
        | some map => do
          let (outer, inner) ← map.get glyph
          v.store.delta outer inner instance_
        | none => pure 0
      | none => pure 0
    return verticalOrigin false (some (t.defaultVertOriginY, own)) glyph 0 0 + changed
  | none =>
    let lines ← f.lineMetrics instance_ .harfBuzz
    match boxOf? outlines? glyph, vertical?, outlines? with
    -- in an instance the origin is the phantom point above the glyph, which varies with its outline
    | some _, some _, some (.trueType s) => return ((← s.glyph Fonts.mostNesting [] glyph Fonts.mostWork).1.phantoms[2]!).2
    | some box, some m, _ => return verticalOrigin true none glyph box.top (← m.get glyph).bearing
    | some box, none, _ => return box.top + ((lines.ascender - lines.descender - (box.top - box.bottom)) / 2).floor
    -- in the middle of the line for an empty glyph, and at its upper end in a font without outlines
    | none, _, some (.trueType _) | none, _, some (.cff ..) => return ((lines.ascender - lines.descender) / 2).floor
    | none, _, _ => return lines.ascender

/-- The marks of a line put on their letters where the font says nothing of it (`Layout.Profile.placesMarks`): each run of marks behind a letter, by the boxes of all. `origins` are those of a vertical line,
which such a mark has none of: it goes with that of its letter. -/
def withMarks (db : Database) (boxOf : Nat → Option Box) (hasOutlines : Bool) (goingBack : Spot → Spot) (widthOf : Nat → Read Rat) (d : Direction) (unitsPerEm : Nat) (page : Page) : Read Page := do
  -- a glyph that was deleted is no mark any more
  let isMarkOf (db : Database) (x : Item) : Bool := isMarkOf db x.char && !x.isDeleted && !x.isLetter
  if !hasOutlines then
    -- letters whose boxes nobody knows: the marks behind them lose their widths alone
    let behind := (page.items.foldl (init := (#[], false)) fun (all, isBehind) x => let isMark := isMarkOf db x; (all.push (isBehind && isMark && db.generalCategory x.char = .Mn), isBehind || !isMark)).1
    return { page with spots := page.spots.zipIdx.map fun (s, k) => if behind.getD k false then goingBack s else s }
  let mut spots := page.spots
  let mut letter? : Option (Nat × Box × Rat × Item) := none
  let gap : Rat := (unitsPerEm / 16 : Nat)
  let mut last := 0
  let mut lastPart := 0
  let mut around? : Option Box := none
  for k in [0 : page.items.size] do
    let some x := page.items[k]? | continue
    if !isMarkOf db x then
      let width ← widthOf x.glyph
      -- the marks stand over the whole width of a letter, whatever its outline is; one without an outline has no height
      let box := (boxOf x.glyph).getD ⟨0, 0, 0, 0⟩
      -- where the letter stands counts, for a mark that is above a letter never goes down, nor one below it up
      let own := spots.getD k {}
      letter? := some (k, ⟨own.xPlacement, box.bottom + own.yPlacement, own.xPlacement + width, box.top + own.yPlacement⟩, width, x)
      last := 0
      around? := letter?.map (·.2.1)
      continue
    let some (at_, whole, width, own) := letter? | continue
    let some box := boxOf x.glyph | continue
    let place := placeOfMark db x.char
    if place = 0 then continue
    -- the part of a ligature that the mark is on
    let count := if own.class_ = Gdef.GlyphClass.ligatureGlyph then own.components else 1
    let n := if x.ligature ≠ 0 && x.ligature = own.ligature && x.component ≠ 0 then min (x.component - 1) (count - 1) else count - 1
    let isSame := place = last && n = lastPart
    let start := if isSame then around?.getD whole else
      let n := if d = .rightToLeft then count - 1 - n else n
      if count ≤ 1 then whole else { whole with left := whole.left + (width * n / count).floor, right := whole.left + (width * n / count).floor + (width / count).floor }
    let (after, (px, py)) := besideLetter place gap (d = .rightToLeft) start box
    around? := some after
    last := place
    lastPart := n
    let there := spots.getD at_ {}
    spots := spots.modify k fun s => { s with xPlacement := px - there.xPlacement, yPlacement := py - there.yPlacement, on? := some at_, isJoined := false, xAdvance := 0, yAdvance := 0 }
  return { page with spots }

/-- Characters that control others and are not seen: they have no width, and no glyph of theirs is drawn.
[`script-buginese#terms/10`, `script-javanese#terms/11`, `script-myanmar#terms/11`, `script-sinhala#terms/15`] -/
def isInvisible (db : Database) (c : Nat) : Bool := db.isDefaultIgnorableCodePoint c

/-- The scripts of East Asia, whose text has features of its own for its spaces. -/
def cjk : List String := ["hani", "hans", "hant", "hira", "kana", "hrkt", "jpan", "kore", "bopo"]

end Shaping

/-- Whether the old table is used for the kerning of a text (`recom#kern-table/6-8`): only when `GPOS` has no lookup for the feature `kern` in the
language of the text. Its other features come after it then. -/
def usesKernTable (hasKern : Bool) (gposKernLookups : Option Nat) : Bool := hasKern && gposKernLookups.all (· = 0)

/-- What an instance has in the place of some glyphs, for a client that does nothing else of `GSUB`: a font that varies needs that, whatever its text is (`features_pt#tag-rvrn/22,24`). -/
def Font.requiredGlyphs (f : Font) (instance_ : Coordinates) (glyphs : List Nat) : Read (List Nat) := do
  let d ← definitionsOf f
  let subs ← Shaping.substitutions f d instance_ [] []
  let some c := subs.choices? | return glyphs
  let b ← { subs with language := ← c.withoutScripts }.applyFirst firstOfAll (fun _ => 1) false { items := (glyphs.map fun glyph => ({ glyph, class_ := d.classOf glyph false false } : Item)).toArray }
  return b.items.toList.map (·.glyph)

open Shaping in
/-- The glyphs of a text (`ttochap1#text-processing-with-opentype-layout`), in the order in which they stand on the line: from left to right,
or from top to bottom.

1. What comes in is the characters of a text (`script-thaana#analyze-characters/1`, `script-lao#analyze-characters/1`). Each has the glyph of `cmap` (`script-standard#shaping-with-otls/1`, `script-thaana#shape-glyphs-with-otls/1`,
   `script-lao#shape-glyphs-with-otls/1`), with a pair of its own in text from right to left.
2. `GSUB`: first `rvrn`, then what is for the direction, the language and the composition, and then what the model of the script does.
3. The kerning of the old table `kern`, for a font whose `GPOS` has none for the text (`recom#kern-table/6-8`).
4. `GPOS`: every lookup of the features that are on, in the order of the font, on the widths of the glyphs in this instance.
[`ttochap1#text-processing-with-opentype-layout/1,3-5`, `vmtx#overview/19`] -/
def Font.layout (f : Font) (instance_ : Coordinates) (text : List Nat) (o : TextOptions := {}) (db : Database := Unicode.reference) :
    Read (List PlacedGlyph) := do
  let d := { ← definitionsOf f with forgivesSets := o.profile.forgivesSets }
  let scripts := o.profile.tagsOf (scriptTagsOf o.script) o.script
  let languages := languageTagsOf o.language
  let subs ← substitutions f d instance_ scripts languages
  let subs := { subs with language := ← match subs.choices? with
    | some c => if o.profile.looksUpEverywhere.isEmpty then pure subs.language else c.withOthers subs.language o.profile.looksUpEverywhere
    | none => pure subs.language }
  let pos ← positions f instance_ scripts languages
  let there := (← Shaping.tagsOf subs.choices? subs.language) ++ (← Shaping.tagsOf pos.choices? pos.language)
  let isVertical := !o.direction.isHorizontal
  -- a line can be laid out in another direction than it is asked for: then its characters come in the opposite order
  let turned? := o.profile.turnedInto? db o.script text o.direction
  let direction := turned?.getD o.direction
  let source := if turned?.isSome then turned db text else (List.range text.length).zip text
  let occasion : Occasion := {
    isVertical, isRightToLeft := o.direction = .rightToLeft, turnsGlyphs := o.turnsGlyphs, isCjk := cjk.contains o.script.toLower
    spacesCjk := o.spacesCjk, there := there.eraseDups, asked := o.features }
  -- `cmap`
  let mapping ← f.mapping
  let items ← mapping.glyphs d (o.profile.isMark db) (source.map (·.2))
  -- each knows its place in the text as somebody wrote it
  let places := (source.map (·.1)).toArray
  let items := items.map fun x =>
    let own := (List.range' x.cluster (x.last + 1 - x.cluster)).map fun k => places.getD k k
    { x with origin := own.foldl min (own.headD 0), cluster := own.foldl min (own.headD 0), last := own.foldl max 0, veil := o.profile.veils db x.char }
  -- what the user asks for a part of the text
  let items := if o.profile.usersDecide then items else items.map fun x => o.parts.foldl (init := x) fun x (first, stop, tag, value) =>
    if first ≤ x.cluster ∧ x.cluster < stop then x.set tag value else x
  -- upright glyphs and those on their side have different features, where the client turns glyphs
  let items := if isVertical && o.turnsGlyphs && o.profile.default?.isNone then items.map fun x => x.set (Occasion.verticalOff db x.char) 0 else items
  -- what is for the ends of a line and for words in capitals
  let items := if o.profile.default?.isNone then
      let capitals := inCapitals db (items.map (·.char)).toArray
      items.zipIdx.map fun (x, k) =>
        let x := if capitals.getD k false && !connecting.contains o.script.toLower && (occasion.says? "cpsp").isNone && !o.features.any (fun (tag, value) => value ≠ 0 && Occasion.excludes tag "cpsp") then x.set "cpsp" 1 else x
        (Layout.bounds occasion (o.startsLine && k = 0) (o.endsLine && k + 1 = items.length)).foldl (fun x tag => if (occasion.says? tag).isNone then x.set tag 1 else x) x
    else items
  let items := if o.profile.hasFractions then
      -- only in a font with rules for `frac`, or for `numr` and `dnom` both. A feature that somebody has off is none of them, unless they ask for it in a part of the text again, be that another part
      let isThere (tag : String) : Bool := there.contains tag && ((occasion.says? tag).getD 1 ≠ 0 || o.parts.any fun (_, _, own, value) => own = tag && value ≠ 0)
      let canBe := isThere "frac" || isThere "numr" && isThere "dnom"
      let parts := if canBe then fractionParts (fun c => db.generalCategory c = .Nd) (items.map (·.char)).toArray (sharesDigits := true) else #[]
      -- what somebody asks for the glyph itself counts before this, and a number for the whole text has its first bit on here
      items.zipIdx.map fun (x, k) => { x with asked := x.asked ++ ((parts.getD k []).filter isThere).map fun tag => (Tag.of tag, (occasion.says? tag).getD 0 ||| 1) }
    else items
  -- where somebody asks for `frac`, the digits before a slash have `numr` and those behind it `dnom` without being asked for (`features_ae#tag-dnom/8`, `features_ko#tag-numr/9`), and the slash `numr`, whose page turns it into
  -- one for fractions. What somebody says of these two for a character counts before that
  let items := if o.profile.default?.isSome then items else
    let parts := fractionParts (fun c => db.generalCategory c = .Nd) (items.map (·.char)).toArray [0x2F, 0x2044]
    items.zipIdx.map fun (x, k) =>
      let said? (tag : String) : Option Nat := (o.parts.reverse.find? fun (first, stop, own, _) => own = tag && first ≤ x.cluster && x.cluster < stop).map (·.2.2.2) <|> occasion.says? tag
      let own := (parts.getD k []).filter (· ≠ "frac")
      -- the slash itself goes with what is before it
      let own := if parts.getD k [] = ["frac"] then ["numr"] else own
      if (said? "frac").getD 0 = 0 then x else own.foldl (fun x tag => if (said? tag).isSome then x else x.set tag 1) x
  let count ← f.numGlyphs
  let glyphOf (c : Nat) : Option Nat := match mapping.glyph c with
    | .ok glyph => if glyph = 0 ∨ glyph ≥ count then none else some glyph
    | .error _ => none
  let shaper := o.profile.modelOf o.script (Script.modelOf o.script o.isOlder) (← subs.choices?.mapM (·.record? scripts)).join
  -- a font with Apple's rules for its glyphs has all that its scripts need in them, and no model of OpenType's is used
  let hasGsub := (← f.known? (.of "GSUB") Gsub.Header.read).isSome
  let apple := o.profile.apple
  let chains? ← if isVertical && hasGsub && apple.prefersGsubInColumns then pure none else Apple.chainsOf f
  let scriptModel := shaper
  let shaper := if chains?.isSome then .standard else shaper
  let occasion := { occasion with default? := o.profile.default?.map fun (isOn : String → Occasion → String → Bool) => isOn shaper.name occasion }
  let occasion := if o.profile.fixed.isEmpty then occasion else { occasion with asked := occasion.asked.filter fun (tag, _) => !o.profile.fixed.contains (shaper.name, tag) }
  let items := if o.profile.fixed.isEmpty then items else items.map fun x => { x with asked := x.asked.filter fun (own, _) => !o.profile.fixed.any fun (model, tag) => model = shaper.name && Tag.of tag = own }
  let asked? (tag : String) : Option Nat := if o.profile.usersDecide then occasion.says? tag else none
  let isOff (tag : String) : Bool := o.profile.usersDecide && occasion.value tag = 0 && (occasion.says? tag).isSome && o.parts.all (fun (_, _, own, value) => own ≠ tag || value = 0) && !Script.ofPlaces.contains tag
  let subs := { subs with asked?, isOff }
  -- a dotted circle in a sequence that is forbidden
  let items := if o.profile.circlesForForbidden.contains shaper.name then
      (Script.Universal.apart db items).flatMap fun x =>
        if x.isApart then let glyph := (glyphOf Script.dottedCircle).getD 0; [{ x with char := Script.dottedCircle, glyph, class_ := d.classOf glyph false false, last := x.cluster, isApart := false }, { x with isApart := false }]
        else [x]
    else items
  -- a mark that nothing can be before
  let items := match items, glyphOf Script.dottedCircle with
    | x :: _, some glyph =>
      if o.profile.hasCircleAtStart && o.isAtStart && o.before.isEmpty && isMarkOf db x.char then
        { x with char := Script.dottedCircle, glyph, class_ := d.classOf glyph false false, veil := .seen } :: items
      else items
    | _, _ => items
  -- the characters as the engine asks the font for them
  let own := o.profile.of shaper
  let own ← if own.joinsUnlessMarked shaper.name && occasion.says? "mark" ≠ some 0 && (← pos.choices?.mapM fun c => return (← c.record? scripts).any (scriptTagsOf o.script |>.contains ·.scriptTag)).getD false && (← Shaping.tagsOf pos.choices? pos.language).contains "mark" then pure { own with composition := .throughParts, composesExcluded := fun _ => false } else pure own
  let items := normalized db own (shaper = .arabic) glyphOf (fun glyph c => d.classOf glyph (o.profile.isMark db c) false) items
  -- a part of a text is of the numbers that its glyphs have by now: what a reader sees as one is asked for as one, and so are marks that changed their order
  let starts := graphemes db text.toArray
  let items := if !o.profile.usersDecide then items else
    let isWhole := o.clusters.isMonotone && (o.clusters.isByGrapheme || turned?.isSome)
    let ends := starts.zipIdx.foldl (init := (starts.map fun _ => 0)) fun ends (start, k) => ends.set! start k
    let items := if !isWhole then items else items.map fun x =>
      let (a, b) := (starts.getD x.cluster x.cluster, starts.getD x.last x.last)
      { x with cluster := min a b, last := max (ends.getD a 0) (ends.getD b 0) }
    let inText {α : Type} (all : List α) : List α := if turned?.isSome then all.reverse else all
    let numbers := inText (o.clusters.numbers starts (inText (items.map fun x => (x.origin, x.cluster, x.last))))
    -- marks that changed their order are of one number from now on, also when one of them goes away
    let lasts := (items.zip numbers).foldl (init := Array.replicate (text.length + 1) 0) fun lasts (x, number) => lasts.modify number (max · x.last)
    let items := if !o.clusters.isMonotone then items else (items.zip numbers).map fun (x, number) => { x with cluster := number, last := max x.last (lasts.getD number 0) }
    let parts := o.parts.filter fun (_, _, tag, _) => !o.profile.fixed.contains (shaper.name, tag)
    (items.zip numbers).map fun (x, number) =>
      let own := parts.filter fun (first, stop, _) => first ≤ number && number < stop
      { x with asked := (own.reverse.map fun (_, _, tag, value) => (Tag.of tag, value)) ++ x.asked }
  let items := if o.profile.replacesSpaces then items.map fun x => match if x.glyph = 0 then (standsFor x.char).bind glyphOf else none with
      | some glyph => { x with glyph, class_ := d.classOf glyph false false }
      | none => x
    else items
  let items ← if o.profile.mirrors o.direction then mirrored (o.profile.mirrorOf? db) mapping d items else pure items
  let items := if isVertical && o.profile.hasVerticalForms && !there.contains "vert" then items.map fun x => match (verticalForms.find? (·.1 = x.char)).bind fun (_, c) => (glyphOf c).map (c, ·) with
      | some (c, glyph) => { x with char := c, glyph, class_ := d.classOf glyph false false }
      | none => x
    else items
  -- `GSUB`
  let found? ← subs.choices?.mapM (·.record? scripts)
  let isOld := o.profile.hasOldRules && found?.join.any fun r => (scriptTagsOf o.script).head? ≠ some r.scriptTag && !o.profile.newerTags.any (Tag.of ·.2 = r.scriptTag)
  let most := o.profile.mostAround
  let model := model db o.profile glyphOf isVertical o.script.toLower isOld (o.before.drop (o.before.length - most)) (o.after.take most)
    (fun glyph => match f.horizontalMetrics.bind (·.get glyph) with | .ok m => m.advance ≠ 0 | .error _ => false) shaper
  let value (tag : String) : Nat := occasion.value tag
  let staging? := o.profile.staging? shaper.name isVertical there
  let fields? := if !o.profile.sharesBits then none else some <| ((("kern" :: there).eraseDups.mergeSort (· ≤ ·)).foldl (init := (([] : List (String × Nat × Nat)), 0)) fun (fields, next) tag =>
    let parts := (o.parts.filter (·.2.2.1 = tag)).map (·.2.2.2)
    let whole := occasion.value tag
    -- the parts of a fraction have a bit of their own, whoever asks for them; one that nobody has on is none
    let isFraction := ["frac", "numr", "dnom"].contains tag
    if parts.isEmpty && whole ≤ 1 && !isFraction || tag = "rand" then (fields, next)
    -- one that somebody has off in a part of the text, and nobody on anywhere, has none
    else if whole = 0 && parts.all (· = 0) && !Script.ofPlaces.contains tag then ((tag, Script.bitsOfFeatures, 0) :: fields, next)
    else
      let size := min 8 ((parts.foldl max whole).log2 + 1)
      if next + size ≤ Script.bitsOfFeatures then ((tag, next, size) :: fields, next + size) else ((tag, Script.bitsOfFeatures, 0) :: fields, next)).1
  let subs := { subs with fields? }
  let b : Buffer := { items := items.toArray, work := o.mostWork, isMonotone := o.clusters.isMonotone }
  let b ← match chains? with
    | some (chains, isExtended) => do
      let named ← match ← f.table? (.of "feat") with
        | some own => pure ((Apple.featureNames own).toOption.getD [])
        | none => pure []
      let tags ← match ← f.table? (.of "ltag") with
        | some own => pure ((Apple.languageTags own).toOption.getD [])
        | none => pure []
      let settings (asked : List (String × Nat)) : List Apple.Setting := apple.settings named tags o.language asked
      let whole := settings o.features
      let parts : Array (List Apple.Setting) := if o.parts.isEmpty then #[] else
        ((List.range text.length).map fun place => settings (o.features ++ (o.parts.filter fun (first, stop, _) => first ≤ place && place < stop).map fun (_, _, tag, value) => (tag, value))).toArray
      let change (x : Item) (glyph : Nat) : Item := let own := Buffer.make d x glyph; if apple.hidesChanged then { own with isMade := x.isMade, veil := x.veil } else own
      -- glyphs in another order, and a ligature with what stands between its components, are of all their characters
      let join (all : List Item) : List Item := let (first, last) := (all.foldl (min · ·.cluster) (all.headD default).cluster, all.foldl (max · ·.last) 0); all.map fun x => { x with cluster := first, last }
      let merge (items : Array Item) (first last : Nat) : Array Item :=
        let own := (List.range' first (last + 1 - first)).filterMap (items[·]?)
        (join own).zipIdx.foldl (init := items) fun items (x, k) => items.set! (first + k) x
      let tools : Apple.Tools := { count, change, join, merge, ends := { startsLine := o.startsLine, endsLine := o.endsLine }, how := apple.morph }
      let items ← Apple.metamorphosed chains isExtended direction whole parts tools o.mostWork b.items
      pure { b with items }
    | none => subs.applyFirst firstOfAll (fun tag => (asked? tag).getD 1) o.profile.firstWithAllTypes b
  let b ← if o.profile.hasCharactersFirst && shaper ≠ .standard then subs.apply (there.eraseDups.filter ofCharacters) value b else pure b
  -- in a font without a dotted circle a mark that has no base stands on the glyph for missing characters
  let circles : Script.Circles := { glyph? := if o.profile.hasCircles shaper.name && (!o.profile.needsCircle || (glyphOf Script.dottedCircle).isSome) then some ((glyphOf Script.dottedCircle).getD 0) else none, areShared := o.profile.sharesCircles, kinds := o.profile.clusters shaper.name, classes := o.profile.classes shaper.name, own := o.profile.circle shaper.name, isLastVowelFirst := o.profile.isLastVowelFirst, period? := o.profile.circlePeriod?, signs := o.profile.signs shaper.name }
  let b ← model.prepare circles subs b
  -- where the forms of a word are known before what somebody asks for a part of it, that takes their place, and otherwise they stay
  let b := match shaper with
    | .arabic | .syriac | .hangul => { b with items := b.items.map fun x => { (x.asked.foldr (fun (tag, value) x => { x with features := (tag, value) :: x.features.filter (·.1 ≠ tag) }) x) with asked := [] } }
    | .universal => { b with items := b.items.map fun x => { x with asked := x.asked.filter fun (tag, _) => !(Script.joiningFeatures.map Tag.of).contains tag } }
    | _ => b
  let own (tag : String) : Nat := if model.off.contains tag then 0 else if occasion.default?.isSome then value tag else Script.needed model.features value tag
  let others := there.eraseDups.filter fun tag => !firstOfAll.contains tag && !(tag = "vert" && there.contains "vrt2" && !o.turnsGlyphs) && !(o.profile.hasCharactersFirst && shaper ≠ .standard && ofCharacters tag)
  let stages := (staging?.map (·.stages)).getD model.stages
  -- a font without rules for the forms of its letters: they come where those would be, behind the first stages
  let formsOf := ["isol", "fina", "medi", "init"]
  let b ← if chains?.isSome then pure b else if o.profile.hasPresentationForms && shaper = .arabic && !isVertical && !formsOf.any there.contains then do
      let front := stages.takeWhile fun stage => !stage.features.any formsOf.contains
      let behind := (stages.drop front.length).dropWhile fun stage => stage.features.any formsOf.contains
      let orders := model.orders.map (· circles)
      let b ← subs.run front orders [] own (staging?.map (·.manner)) b
      let b := { b with items := (Script.Presentation.apply db glyphOf d (fun x => !x.isMade && x.veil != .seen && x.char ≠ 0x200C) o.profile.presentationLigatures o.profile.ownLigatures (fun x tag => Script.valueOf own x tag asked?) b.items.toList).toArray }
      subs.run behind (orders.drop (front.countP fun | .order => true | _ => false)) others own (staging?.map (·.manner)) b
    else subs.run stages (model.orders.map (· circles)) others own (staging?.map (·.manner)) b
  -- `GPOS`
  let head ← f.head
  let vertical? ← if isVertical then f.verticalMetrics? else pure none
  let metrics ← f.horizontalMetrics
  -- a font without heights has one for all glyphs: that of its lines
  let height ← if isVertical && vertical?.isNone then (do let l ← f.lineMetrics instance_ .harfBuzz; pure (l.ascender - l.descender)) else pure 0
  let variations? ← if isVertical then f.vvar? else f.hvar?
  let outlines? := (f.outlines instance_).toOption
  let widthOf (glyph : Nat) : Read Rat :=
    if glyph ≥ count then pure 0
    else match vertical? with
      | some m => advance f instance_ m variations? outlines? true glyph
      | none => if isVertical then pure height else advance f instance_ metrics variations? outlines? false glyph
  let lacks (c : Nat) : Bool := o.profile.replacesSpaces && (standsFor c).any (· = 0x0020) && (glyphOf c).isNone
  let digits := (List.range 10).map (0x30 + ·)
  let widths ← if b.items.any fun x => lacks x.char then (digits ++ [0x2E, 0x2C]).filterMapM fun c => (glyphOf c).mapM fun glyph => return (c, ← widthOf glyph) else pure []
  let hasGpos := (← f.known? (.of "GPOS") Gpos.Header.read).isSome
  let pointOf (glyph point : Nat) : Read (Option (Rat × Rat)) := do
    let some outlines := outlines? | return none
    return (← outlines.get glyph).points[point]?.map fun p => (p.x, p.y)
  -- who puts the glyphs in their places: `kerx` belongs to `morx` as `GPOS` does to `GSUB` (`docs/open-points.md`)
  let kerx? ← Apple.kerxOf f apple count instance_.toList pointOf
  let hasGpos := hasGpos && !(kerx?.isSome && (chains?.isSome || !hasGsub))
  let pos := if hasGpos then pos else {}
  -- the old kerning, where `GPOS` has none for the text
  let kernTag := if isVertical then "vkrn" else "kern"
  let kernLookups? ← pos.choices?.mapM fun c => do
    return (← c.lookups pos.language pos.replaced fun | none => false | some tag => tag = Tag.of kernTag).length
  let kerning ← if !usesKernTable true kernLookups? then pure [] else match kerx?, ← f.table? (.of "kern") with
    | some all, _ => pure all
    | none, some own => if o.profile.usesKern scriptModel.name then pure ((Apple.kernOf own count apple.kern).toOption.getD []) else pure []
    | none, none => pure []
  let isMachine : Apple.Subkern → Bool := fun s => match s.kerning with | .pairs .. => false | _ => true
  -- a mark that loses its width
  let movesMarks := !hasGpos && kerx?.isNone && !kerning.any (·.isCrossStream)
  let goingBack (p : Spot) : Spot :=
    let p := if o.profile.marksGoBack && movesMarks && chains?.isNone && !direction.isReversed then { p with xPlacement := p.xPlacement - p.xAdvance, yPlacement := p.yPlacement + p.yAdvance } else p
    { p with xAdvance := 0, yAdvance := 0 }
  let marksHaveWidths := model.marksHaveWidths || (kerx?.isSome && !hasGpos) || (chains?.isSome && !(apple.cancelsWidths && scriptModel = .standard)) || (apple.keepsWidthsForMachines && kerx?.isNone && kerning.any isMachine)
  -- `GPOS` sees no glyph that was taken away
  let isDeleted (x : Item) : Bool := chains?.isSome && (x.glyph = Apple.deletedGlyph || apple.morph.staysDeleted && x.isDeleted)
  let b := if hasGpos && chains?.isSome then { b with items := (Apple.withoutDeleted isDeleted b.items.toList).toArray } else b
  let spots ← b.items.mapM fun x => do
    let width ← widthOf x.glyph
    let width := if lacks x.char && !x.isMade then (spaceWidth? head.unitsPerEm width (fun c => if isVertical then none else (widths.find? (·.1 = c)).map (·.2)) x.char).getD width else width
    let isMark := x.class_ = Gdef.GlyphClass.markGlyph && !marksHaveWidths
    -- what `GPOS` adds to a width of 0 counts
    let isStretched := o.profile.stretchesInFront && x.classes.contains "stch"
    let own : Spot := if isVertical then { yAdvance := width } else { xAdvance := width }
    return if isInvisible db x.char && !x.isMade && !o.profile.hidesLate || isStretched then ({} : Spot)
      else if isMark && !o.profile.marksLoseWidthsLate shaper.name then goingBack own else own
  let s : Setting := { definitions := d, direction, cutsAtJoints := o.profile.cutsAtJoints, attachesAtOnce := o.profile.attachesAtOnce, joinsBackwards := o.profile.joinsBackwards, instance_
                       unitsPerEm := head.unitsPerEm, xPpem? := o.size?, yPpem? := o.size?, pointOf }
  -- glyphs whose own widths are fixed have no kerning unless somebody asks for it
  let alternates ← if o.profile.default?.isSome || occasion.kernsAlternates then pure [] else coveredBy pos (if isVertical then "vpal" else "palt")
  let items := if alternates.isEmpty || (occasion.says? kernTag).isSome then b.items else b.items.map fun x => if (Common.coverageIndex alternates x.glyph).isSome then x.set kernTag 0 else x
  -- a vertical line goes through a point above the middle of each glyph, and what is attached to a glyph is placed by where that stands
  let spots ← if isVertical && o.profile.hasVerticalOrigins then
      let vertical? ← f.verticalMetrics?
      let own ← f.horizontalMetrics
      let across? ← f.hvar?
      (items.zip spots).mapM fun (x, s) => do
        if x.glyph ≥ count then return s
        let middle := ((← advance f instance_ own across? outlines? false x.glyph) / 2).floor
        return { s with xPlacement := s.xPlacement - middle, yPlacement := s.yPlacement - (← verticalOriginOf f outlines? instance_ vertical? x.glyph) }
    else pure spots
  let page : Page := { items, spots, work := b.work }
  let kerning := if hasGpos && apple.isSimpleBesideGpos then kerning.filter fun s => !isMachine s && !s.isCrossStream else kerning
  let page ← if kerning.isEmpty then pure page else
    Apple.kerned kerning direction apple.kern { startsLine := o.startsLine, endsLine := o.endsLine } (fun x => x.class_ ≠ Gdef.GlyphClass.markGlyph && x.veil = .seen) (fun x => Script.valueOf value x kernTag asked? ≠ 0) page
  -- space between all glyphs, by the size of the text
  let wider ← Apple.trackOf f apple isVertical o.track o.points?
  let page := if wider = 0 then page else
    let starts := graphemes db text.toArray
    { page with spots := (page.items.zip page.spots).zipIdx.map fun ((x, p), k) =>
        if isInvisible db x.char && !x.isMade || apple.tracksGraphemes && k ≠ 0 && (starts.getD x.origin x.origin ≠ x.origin || goesOn db x.char) then p
        else if isVertical then { p with yAdvance := p.yAdvance + wider } else { p with xAdvance := p.xAdvance + wider } }
  let page ← match pos.choices? with
    | none => pure page
    | some c =>
      let needed (tag : String) : Bool := model.positioning.contains tag
      let lookups ← c.lookups pos.language pos.replaced fun
        | none => true
        | some tag => needed tag.toString || there.contains tag.toString
      lookups.foldlM (init := page) fun page (lookup, tags) => do
        let isOn (x : Item) : Bool := tags.any fun
          | none => true
          | some tag =>
            let tag := tag.toString
            -- what a page requires is on until somebody turns it off. The pages say that nobody can (`script-standard#features/6`, `script-thaana#features/7`, `script-lao#features/7`), and in every browser everybody can
            -- (`DIFFERENCES.md`, `A feature that a script requires can be turned off`)
            let isAlways := occasion.default?.isNone && needed tag && !["kern", "vkrn", "apkn", "vapk"].contains tag && (occasion.says? tag).isNone
            Script.valueOf (fun tag => if isAlways then 1 else value tag) x tag asked? ≠ 0
        positionAll s pos.steps isOn lookup page (.ofAll ((tags.filter (·.all fun tag => !isOff tag.toString)).map fun | none => {} | some tag => o.profile.positioningManner tag.toString))
  let page := if marksHaveWidths || !o.profile.marksLoseWidthsLate shaper.name then page
    else { page with spots := (page.items.zip page.spots).map fun (x, p) => if x.class_ = Gdef.GlyphClass.markGlyph then goingBack p else p }
  -- marks in a font that places nothing
  let hasOutlines := outlines?.any fun | .none _ => false | _ => true
  let page ← if !o.profile.placesMarks scriptModel.name || !movesMarks then pure page
    else withMarks db (boxOf? outlines?) hasOutlines goingBack (fun glyph => if glyph ≥ count then pure 0 else do advance f instance_ metrics (← f.hvar?) outlines? false glyph) direction head.unitsPerEm page
  let page := if !o.profile.hidesLate || o.keepsInvisible || o.removesInvisible then page else
    { page with spots := (page.items.zip page.spots).map fun (x, p) =>
        if !isInvisible db x.char || x.isMade then p else if isVertical then { p with yPlacement := 0, yAdvance := 0 } else { p with xPlacement := 0, xAdvance := 0 } }
  let spots := page.settle direction o.profile.mostChain?
  -- the pen goes along the line
  let space? := glyphOf 0x20
  -- a glyph that Apple's rules took away goes, and with it whatever width it has
  let isGone (x : Item) : Bool := isDeleted x || !o.keepsInvisible && isInvisible db x.char && !x.isMade && (o.removesInvisible || space?.isNone)
  let glyphs := (page.items.toList.zip spots.toList).map fun (x, p) => if !o.keepsInvisible && isInvisible db x.char && !x.isMade && !isDeleted x then ({ x with glyph := space?.getD x.glyph }, p) else (x, p)
  let inText {α : Type} (all : List α) : List α := if turned?.isSome then all.reverse else all
  let starts := if shaper = .hangul && o.profile.hasSingleJamo then Script.wholeSyllables text.toArray starts else starts
  let numbers := inText (o.clusters.numbers starts (inText (glyphs.map fun (x, _) => (x.origin, x.cluster, x.last))))
  let glyphs := (glyphs.zip numbers).map fun ((x, p), cluster) => ({ x with cluster }, p)
  let glyphs := if direction.isReversed then glyphs.reverse else glyphs
  let glyphs := withoutThose (fun (x, _) => isGone x) (fun (x, _) => x.cluster) (fun (x, p) cluster => ({ x with cluster }, p)) o.clusters.isMonotone glyphs
  let (line, _) := glyphs.foldl (init := (([] : List Inked), (0 : Rat))) fun (line, pen) (x, p) =>
    let advance := if isVertical then p.yAdvance else p.xAdvance
    let (px, py) := if isVertical then (0, -pen) else (pen, 0)
    (⟨x, pen, { glyph := x.glyph, cluster := x.cluster, x := px + p.xPlacement, y := py + p.yPlacement, advance }⟩ :: line, pen + advance)
  -- in the order of the text, and then in that of the line again
  let line := if direction.isReversed then line else line.reverse
  let line ← if o.profile.stretchesInFront then stretchedInFront widthOf direction.isBackward (isOfWord db) line else stretched widthOf isVertical direction.isBackward line
  return (if direction.isReversed then line.reverse else line).map (·.placed)

end Fonts
