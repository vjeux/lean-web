import Fonts.Script.Joining
import Fonts.Gen.Scripts

/-!
# Scripts whose glyphs keep their order

What the pages about standard scripts, Arabic, Syriac, Hebrew, Thaana, Thai, Lao and Hangul say of a text (`script-standard`, `script-arabic`,
`script-syriac`, `script-hebrew`, `script-thaana`, `script-thai`, `script-lao`, `script-hangul`): which marks can be on a base, and the
features that are applied, one after the other in the order of the page.
-/

namespace Fonts.Script

open Layout Unicode

/-- What a script model does with a text before its glyphs are put somewhere.
[`script-buginese#feature-tag-dist/3`, `script-javanese#feature-tag-dist/4`, `script-myanmar#feature-tag-dist/3`, `script-use#positional-feature-application-gpos/16`] -/
structure Model where
  /-- The characters of the text, and with them the glyphs, before any feature: their classes, their clusters, and which feature is on for which of them. -/
  prepare : Circles → Substitutions → Buffer → Read Buffer := fun _ _ b => .ok b
  /-- The stages in which `GSUB` is applied, as the page has them. -/
  stages : List Stage
  /-- What is done with the glyphs between two of these stages, one after the other. -/
  orders : List (Circles → Substitutions → Buffer → Read Buffer) := []
  /-- The features of the page's list, and those that are off whatever the text asks for. -/
  features : List ScriptFeature := []
  off : List String := []
  /-- The features that put glyphs somewhere. -/
  positioning : List String
  /-- Whether a mark keeps the width that the font has for it. "OT processing cancels the width associated with a mark" (`script-use#positional-feature-application-gpos/15`), and a font gives
  it back with the feature `dist` where a mark needs one (`script-buginese#feature-tag-dist`, `script-javanese#feature-tag-dist`, `script-myanmar#feature-tag-dist`). The pages about Indic
  scripts, Khmer and Hangul say nothing of it, and fonts for these have vowel signs among their marks that stand beside the letter: there the width stays (`docs/open-points.md`). -/
  marksHaveWidths : Bool := false

/-- The features of `GSUB` that a script lists, in their order, and those of `GPOS`. -/
def substitutes (features : List ScriptFeature) : List String := (features.filter (!·.isPositioning)).map (·.tag)
def positions (features : List ScriptFeature) : List String := (features.filter (·.isPositioning)).map (·.tag)

/-- The value that a script gives a feature: one that it needs is always on, and of the others those that are on by default, unless somebody
says otherwise.
[`script-arabic#connection-forms/8`, `script-arabic#required-ligatures/2`, `script-bengali#contextual-alternates/2`, `script-bengali#distances/4`, `script-devanagari#contextual-alternates/2`,
`script-devanagari#distance/4`, `script-gujarati#contextual-alternates/2`, `script-gujarati#distances/4`, `script-gurmukhi#contextual-alternates/2`, `script-gurmukhi#distances/4`,
`script-kannada#contextual-alternates/2`, `script-kannada#distances/4`, `script-malayalam#contextual-alternates/2`, `script-malayalam#distances/4`, `script-oriya#contextual-alternates/2`,
`script-oriya#distances/4`, `script-syriac#required-ligatures/2`, `script-tamil#contextual-alternates/2`, `script-tamil#distances/4`, `script-telugu#contextual-alternates/2`,
`script-telugu#distances/4`, `script-use#positional-feature-application-gpos/6`] -/
def needed (features : List ScriptFeature) (text : String → Nat) (tag : String) : Nat :=
  match features.find? (·.tag = tag) with
  | some { need := .required, .. } => max 1 (text tag)
  | _ => text tag

/-! ## Marks on a base

Each of these pages has classes of marks, and at most one mark of a class can be on a base (`script-arabic#handling-invalid-combining-marks`,
`script-syriac#invalid-combining-marks`, `script-hebrew#handling-invalid-combining-marks`, `script-thai#invalid-combining-marks`). The pages about Thaana and Lao have that, too, and no browser does it
(`thaana`, `lao`). One that has no base, or whose class is there already, begins
a cluster of its own, with a dotted circle: only among the glyphs, and never in the text (`script-arabic#handling-invalid-combining-marks/13`,
`script-hebrew#handling-invalid-combining-marks/10`). -/

/-- Pairs of classes that cannot both be on a base, besides two of the same (`script-arabic#handling-invalid-combining-marks/17`). -/
def apartInArabic : List (String × String) := [("DIAC1", "DIAC2"), ("DIAC2", "DIAC1")]

/-- Whether a mark can be on a base that has marks of some classes already.
[`script-arabic#handling-invalid-combining-marks/16`, `script-hebrew#handling-invalid-combining-marks/13`, `script-syriac#invalid-combining-marks/16`,
`script-thai#invalid-combining-marks/16`] -/
def fits (apart : List (String × String)) (there : List String) (class_ : String) : Bool :=
  !there.contains class_ && !apart.any fun (a, b) => a = class_ && there.contains b

/-- Whether marks can be on a character: a letter, or what stands for one, a dotted circle or `U+00A0`. The pages call a mark invalid that has no "valid consonant base", and all letters of the scripts whose
pages say so are consonants but for the vowels of Thai and Lao, which carry none (`docs/open-points.md`). -/
def isBase (db : Database) (c : Nat) : Bool := match db.generalCategory c with
  | .Lu | .Ll | .Lt | .Lo | .Lm => db.indicSyllabicCategory c ≠ .Vowel_Dependent
  | _ => c = dottedCircle || c = 0x00A0

/-- The cluster at a place of a text of such a script: a base with its marks. `classes` has the classes of marks, `isMark` says which characters
combine at all, and `isBase` on which ones; `U+200C` and `U+200D` never begin a cluster. A space is a base only for a mark that has `U+200D` between them: together they
are a sign that stands alone (`script-arabic#handling-invalid-combining-marks/3`, `script-syriac#invalid-combining-marks/3`,
`script-thai#invalid-combining-marks/3`).
[`script-arabic#handling-invalid-combining-marks/1,4`, `script-hebrew#handling-invalid-combining-marks/1`, `script-syriac#invalid-combining-marks/1,4`,
`script-thai#invalid-combining-marks/1,4`] -/
def based (classes : NamedClasses) (apart : List (String × String)) (isMark isBase : Nat → Bool) (characters : Array Nat) (k : Nat) (circle? : Option Nat) : Nat × Option String :=
  if circle?.isSome then (go (characters.size - k) k [] false, some "base")
  else match characters[k]? with
    | none => (0, none)
    | some c =>
      if isMark c then (1 + joiners (characters.size - k) (k + 1), none)
      else (1 + (if isBase c || c = 0x0020 then go (characters.size - k) (k + 1) [] (c = 0x0020) else joiners (characters.size - k) (k + 1)), some "base")
where
  isJoiner (c : Nat) : Bool := c = 0x200D || c = 0x200C
  joiners : (left k : Nat) → Nat
    | 0, _ => 0
    | left + 1, k => if characters[k]?.any isJoiner then 1 + joiners left (k + 1) else 0
  /-- How many marks a base has. `isSpace` says whether it is a space, without `U+200D` behind it. -/
  go : (left k : Nat) → (there : List String) → (isSpace : Bool) → Nat
    | 0, _, _, _ => 0
    | left + 1, k, there, isSpace => match characters[k]? with
      | none => 0
      | some c =>
        let own := classes.of c
        if isJoiner c then 1 + go left (k + 1) there (isSpace && c = 0x200C)
        else if isMark c && !isSpace && own.all (fits apart there) then 1 + go left (k + 1) (own ++ there) false
        else 0

def isMark (db : Database) (c : Nat) : Bool := match db.generalCategory c with
  | .Mn | .Mc | .Me => true
  | _ => false

/-- A text with its clusters numbered, and circles where they are missing.
[`script-arabic#analyzing-the-characters/4`, `script-hebrew#analyzing-the-characters/2`, `script-syriac#analyze-characters/4`, `script-thai#analyze-characters/2`,
`script-thai#shaping-engine/7`] -/
def withBases (db : Database) (classes : NamedClasses) (apart : List (String × String)) (circles : Circles) (d : Definitions) (b : Buffer) :
    Buffer :=
  let characters := b.items.map (·.char)
  let cutting : Cutting := {
    first := based classes apart (isMark db) (isBase db) characters
    isSign := fun k => characters[k]?.any (isMark db)
    circle := [] }
  { b with items := cut cutting circles d (b.items.map fun x => { x with classes := classes.of x.char }) }

/-! ## Sara Am of Thai -/

/-- Sara Am of Thai with its two parts, and the tone marks that the ring goes below. -/
def amParts : List (Nat × Nat × Nat × CodeRanges) := [(0x0E33, 0x0E4D, 0x0E32, [(0x0E47, 0x0E4E)])]

/-- Every Sara Am in its two parts, the ring before the tone marks (`script-thai#invalid-combining-marks/18`). `glyphOf` gives the glyph of a character, if the font has one: without both the letter stays as it is. -/
def splitAm (glyphOf : Nat → Option Nat) (d : Definitions) (items : List Item) (more : CodeRanges := []) (asksFont : Bool := true) : List Item :=
  let glyphOf (c : Nat) : Option Nat := if asksFont then glyphOf c else some ((glyphOf c).getD 0)
  let out := items.foldl (init := ([] : List Item)) fun done x => match amParts.find? (·.1 = x.char) with
    | none => x :: done
    | some (_, ring, letter, tones) => match glyphOf ring, glyphOf letter with
      | some r, some l =>
        let above := done.takeWhile fun y => tones.has y.char || more.has y.char
        let ringOf := { x with char := ring, glyph := r, class_ := d.classOf r true false }
        let letterOf := { x with char := letter, glyph := l, class_ := d.classOf l false false }
        letterOf :: (above ++ ringOf :: done.drop above.length)
      | _, _ => x :: done
  out.reverse

/-! ## The models -/

/-- The first features of all, together (`Layout.early`), and then those of a page one after the other over the whole text. Each feature is applied once, in the stage that the page has for it, and those that
it does not name come with the last stage, as does the one that a language requires (`chapter2#language-system-table`). -/
def inOrder (features : List ScriptFeature) : List Stage := .apply early :: each ((substitutes features).filter (!early.contains ·)) ++ [.rest]

/-- All features of `GSUB` together, each lookup in its place in the font, whatever feature it is of: so a client can do it (`chapter2#lookup-table/19,20`), and so Chromium, Firefox and WebKit do it with every script whose page was
held against them. The pages of these scripts ask for something else, and the browsers are followed (`DIFFERENCES.md`, `The features of a script are applied together`):

- every feature "is applied, one by one", by "as many calls" as there are features, "in the desired order" (`script-standard#shaping-with-otls/4-6`, `script-thaana#shape-glyphs-with-otls/4-6`, `script-lao#shape-glyphs-with-otls/4-6`);
- there is "a fixed order for executing features within a run of text", which is that of the page's list (`script-standard#features/2,3,9`, `script-thaana#features/2,3,6`, `script-lao#features/2,3,6`);
- `ccmp` is "implemented before any other features" (`script-standard#character-composition-and-decomposition/3`, `script-lao#character-composition-and-decomposition/3`).

Of one feature with several lookups all come in this order, as these pages say, too (`script-standard#features/4`, `script-thaana#features/4`, `script-lao#features/4`). -/
def together : List Stage := [.rest]

/-- Latin, Greek, Cyrillic and all other scripts that need nothing special. Other glyphs come first, and then they are put in their places (`script-standard#shaping-engine/3,4`, `script-standard#shaping-with-otls/2`, `script-standard#positioning-glyphs-with-otls/1`). The
features of the page are on by default, and a client can add others and take any away (`script-standard#shaping-with-otls/8,9`, `script-standard#features/7`, `script-standard#standard-ligatures/4`). -/
def standard : Model where
  stages := together
  positioning := positions Scripts.Standard.features

/-- The parts that a stretched mark was taken apart into, with a class and their numbers from 1 on, where they are. -/
def partsInFront (items : List Item) : List Item := go items.length items
where
  go : Nat → List Item → List Item
    | 0, items => items
    | _, [] => []
    | fuel + 1, x :: rest =>
      let more := if x.isMade then rest.takeWhile fun y => y.isMade && y.origin = x.origin && y.char = x.char else []
      if more.isEmpty then x :: go fuel rest
      else (x :: more).zipIdx.map (fun (y, k) => { y with classes := ["stch"], place := k + 1 }) ++ go fuel (rest.drop more.length)

/-- Arabic: letters get their forms, and then the features come one by one (`script-arabic#shaping-with-otls`, `script-arabic#shaping-features`,
`script-arabic#features`, `script-arabic#positioning-glyphs-with-otls`).
[`script-arabic#features/2,3`, `script-arabic#shaping-engine/7,8`, `script-arabic#shaping-with-otls/2,3,5-7`] -/
def arabic (db : Database) (joining : JoiningRules := {}) : Model where
  prepare circles s b := .ok <|
    let b := withBases db Scripts.Arabic.classes apartInArabic circles s.definitions b
    { b with items := withForms db b.items joining }
  stages := inOrder Scripts.Arabic.features
  -- the page has no mark that is stretched; an engine can have one, and asks for this order
  orders := [fun _ _ b => .ok { b with items := (partsInFront b.items.toList).toArray }]
  features := Scripts.Arabic.features
  positioning := positions Scripts.Arabic.features

/-- Syriac, with the forms that Alaph has of its own (`script-syriac#shape-glyphs-with-otls`, `script-syriac#shaping-features`,
`script-syriac#features`, `script-syriac#position-glyphs-with-otls`). `stch` comes first: the mark of an abbreviation in its parts, of which
the last one goes behind the letters that it is above (`script-syriac#stretching-glyph-decomposition`).
[`features_pt#tag-stch/14,15`, `script-syriac#features/2,3`, `script-syriac#shape-glyphs-with-otls/2,3,5-7`, `script-syriac#shaping-engine/7,8`,
`script-syriac#stretching-glyph-decomposition/2,4`] -/
def syriac (db : Database) (joining : JoiningRules := {}) (inFront : Bool := false) : Model where
  prepare circles s b := .ok <|
    let b := withBases db Scripts.Syriac.classes [] circles s.definitions b
    { b with items := withForms db b.items joining }
  stages := [.apply ["stch"], .order, .apply early] ++ each ((substitutes Scripts.Syriac.features).filter fun tag => tag ≠ "stch" && !early.contains tag) ++ [.rest]
  orders := [fun _ _ b => .ok { b with items := (if inFront then partsInFront b.items.toList else encloseAbbreviations b.items.toList).toArray }]
  features := Scripts.Syriac.features
  positioning := positions Scripts.Syriac.features
where
  /-- The letters after a mark of an abbreviation, up to the end of the word. The parts of the mark have a class and their numbers, from 1 on,
  by which they are found again when the width of the letters is known (`Shaping.stretched`), and the last one has another class. -/
  encloseAbbreviations (items : List Item) : List Item := go items.length items
  go : Nat → List Item → List Item
    | 0, items => items
    | _, [] => []
    | fuel + 1, x :: rest =>
      if x.char = 0x070F ∧ x.isMade then
        let parts := x :: rest.takeWhile fun y => y.char = 0x070F && y.cluster = x.cluster
        let rest := rest.drop (parts.length - 1)
        let parts := parts.zipIdx.map fun (y, k) => { y with classes := [if k + 1 = parts.length then "last" else "stch"], place := k + 1 }
        let word := rest.takeWhile fun y => match db.generalCategory y.char with
          | .Lo | .Lm | .Mn | .Mc | .Cf => true
          | _ => false
        enclose parts word ++ go fuel (rest.drop word.length)
      else x :: go fuel rest

/-- Hebrew (`script-hebrew#analyzing-the-characters`, `script-hebrew#shaping-with-otls`, `script-hebrew#shaping-features`,
`script-hebrew#positioning-glyphs-with-otls`).
[`script-hebrew#features/2,3`, `script-hebrew#shaping-engine/7`, `script-hebrew#shaping-with-otls/2,4-6`] -/
def hebrew (db : Database) : Model where
  prepare circles s b := .ok (withBases db Scripts.Hebrew.classes [] circles s.definitions b)
  stages := inOrder Scripts.Hebrew.features
  features := Scripts.Hebrew.features
  positioning := positions Scripts.Hebrew.features

/-- Thaana: other glyphs, and then their places (`script-thaana#shaping-engine/8,9`, `script-thaana#shape-glyphs-with-otls/2`, `script-thaana#position-glyphs-with-otls/1`).

The page has a step before these, in which the engine "verifies valid diacritic combinations" (`script-thaana#analyze-characters/2`, `script-thaana#shaping-engine/7`): a mark without "a valid consonant base", and a second fili on
one letter, stand on a dotted circle, or on the glyph for missing characters in a font without one (`script-thaana#invalid-combining-marks/1,2,4,7,12`), and the circle is among the glyphs alone
(`script-thaana#invalid-combining-marks/10,11`). No browser does that, and here every mark stays where it is, too (`DIFFERENCES.md`, `Marks of Thaana and Lao stand on no dotted circle`). -/
def thaana : Model where
  stages := together
  positioning := positions Scripts.Thaana.features

/-- Thai (`script-thai#analyze-characters`, `script-thai#shape-glyphs-with-otls`, `script-thai#shaping-features`,
`script-thai#position-glyphs-with-otls`).
[`script-thai#features/2,3`, `script-thai#shape-glyphs-with-otls/2,4-6`, `script-thai#shaping-engine/8`] -/
def thai (db : Database) (glyphOf : Nat → Option Nat) (passes : CodeRanges := []) (splitsAll : Bool := false) : Model where
  prepare circles s b := .ok (withBases db Scripts.Thai.classes [] circles s.definitions
    { b with items := (splitAm glyphOf s.definitions b.items.toList passes (asksFont := !splitsAll)).toArray })
  stages := inOrder Scripts.Thai.features
  features := Scripts.Thai.features
  positioning := positions Scripts.Thai.features

/-- Every Sara Am of Lao, which the page's table of classes calls AM (`script-lao#invalid-combining-marks/15`; its other classes are for a check that no browser does), as the two glyphs that it is (`script-lao#invalid-combining-marks/16`): the ring, which goes between the letter and the marks above it that stand right before the Sara Am, and the letter behind it. The page
says it of a letter with a tone mark (`script-lao#analyze-characters/7`). On one without a mark above it leaves the character whole for the font's `ccmp` (`script-lao#analyze-characters/5`), and a ring beside another mark of its
own class is one too many (`script-lao#invalid-combining-marks/14,17`). All browsers take every one apart and put the ring below every mark above, and so does this (`DIFFERENCES.md`, `Every Sara Am of Lao is taken apart`).
`glyphOf` gives the glyph that the font has for a character; a part without one is the glyph for missing characters. -/
def amsOfLao (db : Database) (glyphOf : Nat → Option Nat) (d : Definitions) (items : List Item) : List Item :=
  (items.foldl (init := ([] : List Item)) fun done x =>
    if !(Scripts.Lao.classes.of x.char).contains "AM" then x :: done
    else
      let above := done.takeWhile fun y => db.indicPositionalCategory y.char = .Top
      let part (c : Nat) (isMark : Bool) : Item :=
        let glyph := (glyphOf c).getD 0
        { x with char := c, glyph, class_ := d.classOf glyph isMark false }
      part 0x0EB2 false :: (above ++ part 0x0ECD true :: done.drop above.length)).reverse

/-- Lao: other glyphs, and then their places (`script-lao#shaping-engine/8,9`, `script-lao#shape-glyphs-with-otls/2`, `script-lao#position-glyphs-with-otls/1`).

Before these the page has the same step as that of Thaana (`script-lao#shaping-engine/7`, `script-lao#analyze-characters/2`): a base has one mark of each class, and one that is too many or has no base stands on a dotted circle, or on
the glyph for missing characters (`script-lao#invalid-combining-marks/1,2,4,9,13,14`), among the glyphs alone (`script-lao#invalid-combining-marks/12`). No browser does that, and here every mark stays where it is, too
(`DIFFERENCES.md`, `Marks of Thaana and Lao stand on no dotted circle`). -/
def lao (db : Database) (glyphOf : Nat → Option Nat) : Model where
  prepare _ s b := .ok { b with items := (amsOfLao db glyphOf s.definitions b.items.toList).toArray }
  stages := together
  positioning := positions Scripts.Lao.features

/-! ## Hangul

Syllables of today have characters of their own, and the page is about the others: letters of three kinds, of which several together can make
one jamo (`script-hangul#notation`, `script-hangul#compose-old-hangul-jamo-combinations`). -/

/-- What a letter is in a syllable.
[`script-hangul#notation/2-4`] -/
def jamoKind (c : Nat) : Option String :=
  if 0x1100 ≤ c ∧ c ≤ 0x115F ∨ 0xA960 ≤ c ∧ c ≤ 0xA97C then some "leading"
  else if 0x1160 ≤ c ∧ c ≤ 0x11A7 ∨ 0xD7B0 ≤ c ∧ c ≤ 0xD7C6 then some "vowel"
  else if 0x11A8 ≤ c ∧ c ≤ 0x11FF ∨ 0xD7CB ≤ c ∧ c ≤ 0xD7FB then some "trailing"
  else none

/-- How many letters from a place on are the longest sequence that makes one jamo, and at least one.
[`script-hangul#compose-old-hangul-jamo-combinations/2,3,5,6,8`] -/
def jamoLength (characters : List Nat) : Nat := match characters.head?.bind jamoKind with
  | none => 0
  | some kind =>
    let fitting := Scripts.Hangul.jamos.filter fun (own, letters) => own = kind && letters.isPrefixOf characters
    max 1 ((fitting.map (·.2.length)).foldl max 0)

/-- A syllable of today as one character: "if any of the Jamo sequences being analyzed is capable of forming a Modern Hangul Syllable, the
shaping engine does not apply OpenType features to shape them. Composition […] is expected to be done using the pre-composed section"
(`script-hangul#analyze-the-syllables`).
[`script-hangul#analyze-the-syllables/5,6`] -/
def modern? : List Nat → Option Nat
  | [a, b] => Unicode.Hangul.compose? a b
  | [a, b, c] => (Unicode.Hangul.compose? a b).bind (Unicode.Hangul.compose? · c)
  | _ => none

/-- The syllables of a text where each jamo is one letter, and one without a leading jamo or without a vowel is none: its letters stand alone, without a filler and without the features of jamo. -/
def singleSyllables (characters : Array Nat) : Cutting where
  first k _ :=
    let is (k : Nat) (kind : String) : Bool := characters[k]?.bind jamoKind = some kind
    let index? := characters[k]?.bind Unicode.Hangul.index?
    let size := if index?.isSome then 1 else if is k "leading" && is (k + 1) "vowel" then 2 else 0
    let size := if (size = 2 || index?.any (· % Unicode.Hangul.TCount = 0)) && is (k + size) "trailing" then size + 1 else size
    (max 1 size, if size = 0 then none else some "syllable")
  isSign _ := false
  circle := []

/-- The first letter of the syllable of each one, in the place of its own start: letters of one syllable are one character for a reader. -/
def wholeSyllables (characters starts : Array Nat) : Array Nat := (Array.range characters.size).foldl (init := starts) fun starts k =>
  match (singleSyllables characters).first k none with
  | (size, some _) => (List.range' (k + 1) (size - 1)).foldl (fun starts j => starts.set! j (starts.getD k k)) starts
  | _ => starts

/-- The syllables of a text: a leading jamo, a vowel and maybe a trailing one, each of one letter or of several
(`script-hangul#analyze-the-syllables`), or a character for the first two and a trailing one. What does not fit begins the next syllable
(`script-hangul#handling-invalid-combining-marks`), and no dotted circle comes into it.
[`script-hangul#compose-old-hangul-jamo-combinations/1`, `script-hangul#handling-invalid-combining-marks/1,2`, `script-hangul#introduction/10`, `script-hangul#shaping-engine/8`] -/
def jamoSyllables (characters : Array Nat) : Cutting where
  first k _ :=
    let part (k : Nat) (kind : String) : Nat :=
      if (characters[k]?.bind jamoKind) = some kind then jamoLength (characters.extract k characters.size).toList else 0
    let isOpen (k : Nat) : Bool := (characters[k]?.bind Unicode.Hangul.index?).any (· % Unicode.Hangul.TCount = 0)
    let l := part k "leading"
    let v := if isOpen k then 1 else part (k + l) "vowel"
    let t := if v = 0 then 0 else part (k + l + v) "trailing"
    (max 1 (l + v + t), if l + v = 0 then none else some (if t = 0 then "LV" else "LVT"))
  isSign _ := false
  circle := []

/-- The character for a missing leading jamo, and for a missing vowel (`script-hangul#analyze-the-syllables`). -/
def fillers : Nat × Nat := (0x115F, 0x1160)

/-- The fillers that a syllable needs to have both a leading jamo and a vowel.
[`script-hangul#analyze-the-syllables/2`] -/
def filled (glyphOf : Nat → Option Nat) (part : List Item) : List Item :=
  let kinds := part.map fun x => jamoKind x.char
  if kinds.all (·.isNone) then part
  else
    let leading := part.takeWhile fun x => jamoKind x.char = some "leading"
    let rest := part.drop leading.length
    let filler (c : Nat) : List Item := match part.head?, glyphOf c with
      | some x, some glyph => [{ x with char := c, glyph }]
      | _, _ => []
    let leading := if leading.isEmpty then filler fillers.1 else leading
    let rest := if rest.any fun x => jamoKind x.char = some "vowel" then rest else filler fillers.2 ++ rest
    leading ++ rest

/-- A syllable as it is shaped, and whether it is an old one that has the features of the jamo:

1. One of today is a single character, where the font has it. Without that its jamo stay as they are, and have no feature either.
2. A character for two jamo with an old trailing one behind it is taken apart, as an old syllable has three.
3. An old one gets the fillers that it needs. -/
def syllableOf (glyphOf : Nat → Option Nat) (d : Definitions) (part : List Item) : List Item × Bool :=
  match modern? (part.map (·.char)), part with
  | some c, x :: _ => match glyphOf c with
    | some glyph => ([{ x with char := c, glyph, class_ := d.classOf glyph false false }], false)
    | none => (part, false)
  | none, x :: y :: rest => match (Unicode.Hangul.mapping? x.char).bind (·.mapM fun c => (glyphOf c).map (c, ·)) with
    | some jamo => (jamo.map (fun (c, glyph) => { x with char := c, glyph }) ++ y :: rest, true)
    | none => (filled glyphOf part, true)
  | _, _ => (filled glyphOf part, true)

/-- A syllable by what the font has (`Layout.Profile.hasSingleJamo`), and whether its jamo have their features: one character if there is a glyph for it, or else its jamo, if there are glyphs for all of them. -/
def syllableByGlyphs (glyphOf : Nat → Option Nat) (d : Definitions) (part : List Item) : List Item × Bool :=
  let apart (x : Item) : Option (List Item) := (Unicode.Hangul.mapping? x.char).bind fun first =>
    -- one with a trailing jamo is taken apart twice
    let all := first.flatMap fun c => (Unicode.Hangul.mapping? c).getD [c]
    all.mapM fun c => (glyphOf c).map fun glyph => { x with char := c, glyph, class_ := d.classOf glyph false false }
  match part with
  | [x] => if x.glyph ≠ 0 then (part, false) else match apart x with | some jamo => (jamo, true) | none => (part, false)
  | x :: rest => match (modern? (part.map (·.char))).bind fun c => (glyphOf c).map (c, ·) with
    | some (c, glyph) => ([{ x with char := c, glyph, class_ := d.classOf glyph false false }], false)
    | none => if (Unicode.Hangul.index? x.char).isNone then (part, true) else match apart x with | some jamo => (jamo ++ rest, true) | none => (part, false)
  | [] => ([], false)

/-- The tone marks of old Hangul, which no page has: one that has a width stands before its syllable, and one without behind it. Without a syllable right before it there is a dotted circle in its place, if the
font has one. `parts` are the syllables, each with whether it is one. -/
def withTones (glyphOf : Nat → Option Nat) (d : Definitions) (hasWidth : Nat → Bool) (parts : List (List Item × Bool)) : List Item :=
  (parts.foldl (init := (([] : List (List Item)), false)) fun (done, isSyllable) (part, isWhole) => match part, done with
    | [x], own :: rest =>
      if x.char ≠ 0x302E && x.char ≠ 0x302F then (part :: done, isWhole)
      else if isSyllable || own.all (·.char = dottedCircle) then ((if hasWidth x.glyph then x :: own else own ++ [x]) :: rest, false)
      else (alone x :: done, false)
    | [x], [] => if x.char ≠ 0x302E && x.char ≠ 0x302F then ([part], isWhole) else ([alone x], false)
    | _, _ => (part :: done, isWhole)).1.reverse.flatten
where
  alone (x : Item) : List Item := match glyphOf dottedCircle with
    | some glyph => let circle := { x with char := dottedCircle, glyph, class_ := d.classOf glyph false false }; if hasWidth x.glyph then [x, circle] else [circle, x]
    | none => [x]

/-- Hangul (`script-hangul#shaping-with-otls`, `script-hangul#shaping-features`, `script-hangul#features`): letters are put together with
`ccmp` before anything else (`script-hangul#character-composition-and-decomposition/5`), and then each kind of jamo gets its form in the
syllable by its own feature (`script-hangul#leading-consonant-jamo`, `script-hangul#vowel-jamo`, `script-hangul#trailing-consonant-jamo`).

The engine "replaces" several letters with "the corresponding old Hangul Jamo" (`script-hangul#compose-old-hangul-jamo-combinations`). In a
font these are glyphs without a character, and its `ccmp` makes them, as the page has it for its example. Here the letters of one jamo stay
together in one syllable, and `ccmp` finds them so.
[`features_ko#tag-ljmo/5`, `features_pt#tag-tjmo/5`, `features_uz#tag-vjmo/5`, `script-hangul#analyze-the-syllables/3,4`, `script-hangul#character-composition-and-decomposition/2,4,6`,
`script-hangul#compose-old-hangul-jamo-combinations/4,7`, `script-hangul#features/2,3`, `script-hangul#leading-consonant-jamo/2,3`, `script-hangul#shaping-engine/10`,
`script-hangul#shaping-with-otls/2,4-6`, `script-hangul#trailing-consonant-jamo/2,3`, `script-hangul#vowel-jamo/2,3`] -/
def hangul (glyphOf : Nat → Option Nat) (offForJamo : List String := []) (hasSingles : Bool := false) (tones? : Option (Nat → Bool) := none) : Model where
  prepare _ s b := .ok <|
    let cutting := if hasSingles then singleSyllables (b.items.map (·.char)) else jamoSyllables (b.items.map (·.char))
    let items := cut cutting {} s.definitions (b.items.map fun x => { x with classes := (jamoKind x.char).toList })
    let feature : List (String × String) := [("leading", "ljmo"), ("vowel", "vjmo"), ("trailing", "tjmo")]
    let parts : List (List Item × Bool) := (syllables items).map fun part =>
      let isWhole := part.any (·.kind ≠ "")
      let (part, isOld) := if !hasSingles then syllableOf glyphOf s.definitions part else if isWhole then syllableByGlyphs glyphOf s.definitions part else (part, false)
      let withJamo (x : Item) : Item :=
        let x : Item := if (jamoKind x.char).isSome then offForJamo.foldl (fun (x : Item) tag => x.set tag 0) x else x
        feature.foldl (init := x) fun x (kind, tag) => x.set tag (if isOld && jamoKind x.char = some kind then 1 else 0)
      (part.map withJamo, isWhole)
    let line : List Item := match tones? with
      | some hasWidth => withTones glyphOf s.definitions hasWidth parts
      | none => (parts.map (·.1)).flatten
    { b with items := line.toArray }
  stages := .apply early true :: each ["ljmo", "vjmo", "tjmo"] true ++ [.rest]
  features := Scripts.Hangul.features
  positioning := []
  marksHaveWidths := true

end Fonts.Script
