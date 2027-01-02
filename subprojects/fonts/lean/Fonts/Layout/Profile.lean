import Fonts.Layout.Clusters
import Fonts.Layout.Position
import Fonts.Layout.Features
import Fonts.Apple.Manner
import Fonts.Script.Indic
import Unicode.Normalization.Forms

/-!
# What an engine does with a text before and beside OpenType's lookups

OpenType leaves much to the client: which characters a font is asked for, where a mark without a base stands, how glyphs tell their characters. The fields here are the choices that the engines of browsers make
differently, each in the words of the standard that has the thing (spec 064 DEC-3), and each found by running the engine (`docs/disagreements.md`). The defaults are what the pages say, or nothing where they say nothing.
-/

namespace Fonts.Layout

open Unicode

/-- What characters with a canonical mapping (the Unicode Standard, D62) are asked of the font as. -/
inductive Composition where
  /-- As the text has them. -/
  | kept
  /-- Together where the font has a glyph for the whole, and in parts where it has not. -/
  | preferred
  /-- In parts, and together again where Unicode composes them and the second part is a mark. -/
  | throughParts
  /-- The same, but a character that begins with a mark stays in its parts: a vowel sign whose parts stand on two sides of its letter. -/
  | signsInParts
deriving DecidableEq, Repr, Inhabited

/-- In which order the marks of a letter come to the font: none, or by numbers in the place of their canonical combining classes. -/
structure MarkOrder where
  /-- For some classes another number. -/
  classes : List (Nat × Nat) := []
  /-- Marks that go behind all others of their letter: signs that stand on what is below the letter. -/
  last : List Nat := []
  /-- Marks with a number of their own. -/
  own : List (Nat × Nat) := []
  /-- How many marks behind each other are put in order at most. -/
  most : Nat := 32
  /-- Whether the order of UAX #53 is made of it in Arabic, and its list of marks that are nearest to their letter. -/
  hasArabicOrder : Bool := false
  arabicList : Database → Nat → Bool := Database.isModifierCombiningMark
deriving Inhabited

/-- The stages in which an engine applies the features of `GSUB` for one model, and how each of them goes over a text.
[`chapter2#overview-1/13`] -/
structure Staging where
  /-- The stages, with as many orders among them as the model of the script has. A feature that no stage names is not applied; what a user asks for comes with `Stage.rest`. -/
  stages : List Fonts.Script.Stage := []
  manner : String → Manner := fun _ => {}
deriving Inhabited

/-- Whether a character is a mark, by its General_Category. -/
def isMarkOf (db : Database) (c : Nat) : Bool := match db.generalCategory c with | .Mn | .Mc | .Me => true | _ => false

/-- The choices of an engine. -/
structure Profile where
  /-- By the name of a model, whether the text is vertical, and the features of the font: the stages in the place of those that the page has. -/
  staging? : (model : String) → (isVertical : Bool) → (there : List String) → Option Staging := fun _ _ _ => none
  /-- Features of `GPOS` that go otherwise over a text than as its other ones, and which characters have a veil. OpenType says nothing of characters that nobody sees. -/
  positioningManner : String → Manner := fun _ => {}
  veils : Database → Nat → Veil := fun _ _ => .seen
  /-- Whether fonts with rules under an older tag of an Indic script have them seen as those were made (`Indic.isOld`), and such tags that OpenType no longer has. -/
  hasOldRules : Bool := false
  olderTags : List (String × String) := []
  /-- Whether what a user asks counts more than what the page of a script requires, and more than the place of a glyph: a feature for the start of a word is on for each letter then, or for none. In a part of
  the text it counts beside the place, and for the forms of letters that join in its place. -/
  usersDecide : Bool := false
  /-- Whether all features of a glyph are one number of some bits, in which one that somebody asks for with a value above 1, or for a part of the text, has bits of its own, at most eight. Then a lookup that several features share
  has the bits of all of them for its value, and one that finds no room is off. By the page of `salt` the value is "an index into the array" (`features_pt#tag-salt`), and nothing is said of several. -/
  sharesBits : Bool := false
  /-- Whether characters that nobody sees have the widths of their glyphs while `GPOS` goes over the text, and lose them, with their places along the line, only then. -/
  hidesLate : Bool := false
  /-- Features that a user can't change after all, each with the name of its model. -/
  fixed : List (String × String) := []
  /-- By a script in small letters: how its letters get their forms. -/
  joining : String → Fonts.Script.JoiningRules := fun _ => {}
  /-- Whether a Sara Am of Thai is taken apart also in a font that has no glyphs for its parts. -/
  splitsAllAm : Bool := false
  /-- Whether `rvrn` processes lookups of every type. The page has single substitutions alone (`features_pt#tag-rvrn`). -/
  firstWithAllTypes : Bool := false
  /-- Features that are looked for in the whole font when the script of the text has none. -/
  looksUpEverywhere : List String := []
  /-- The character whose glyph is the mirror image of another one's: by OpenType's own list, or by Unicode's data. -/
  mirrorOf? : Database → Nat → Option Nat := fun _ c => (Registry.mirrored.find? (·.1 = c)).map (·.2)
  /-- By the name of a model: which features are on when nobody asks, in the place of what the pages say; then no feature gives way to another one. -/
  default? : Option ((model : String) → Occasion → String → Bool) := none
  /-- Whether `cv01` to `cv99` come before the features that the forms of a script need (`features_ae#tag-cv01--cv99/62`). -/
  hasCharactersFirst : Bool := true
  /-- Features that jamo don't have. -/
  offForJamo : List String := []
  /-- Whether each jamo of a syllable of Hangul is one letter. By the page several letters can be one (`script-hangul#appendix-b-standard-composition-for-old-hangul-jamos`), and a syllable that lacks its
  first jamo or its vowel gets a filler (`script-hangul#analyze-the-syllables`). -/
  hasSingleJamo : Bool := false
  /-- Whether letters of Arabic have the characters of Unicode for their forms in a font without rules for these (`Script.Presentation`). The page has the forms in `GSUB` alone (`script-arabic#features`). -/
  hasPresentationForms : Bool := false
  /-- The characters for several letters or marks that it takes then, and one that Unicode doesn't have, with what each stands for. -/
  presentationLigatures : List Nat := []
  ownLigatures : List (Nat × List Nat) := []
  /-- By the name of a model: whether the table `kern` counts. The page has it for each font whose `GPOS` has no kerning (`recom#kern-table/6`). -/
  usesKern : String → Bool := fun _ => true
  /-- What it does with Apple's tables, and with `kern`, which both have. By the page a value of `kern` changes the space behind the first of two glyphs, and one below 0 moves them "closer together" (`kern#format-0`). -/
  apple : Apple.Manner := {}
  /-- Whether two joined glyphs both end at the joint (`Setting.cutsAtJoints`), how marks follow their bases (`Setting.attachesAtOnce`), and which two glyphs a cursive lookup joins (`Setting.joinsBackwards`). -/
  cutsAtJoints : Bool := false
  attachesAtOnce : Bool := false
  joinsBackwards : Bool := false
  /-- Whether a lookup whose set of marks the font lacks is as one without a set (`Definitions.forgivesSets`). -/
  forgivesSets : Bool := false
  /-- How many steps it goes along a chain of glyphs that are attached to each other (`Page.settledWithin`). -/
  mostChain? : Option Nat := none
  /-- Whether a character of vertical text is asked for as the one that Unicode has for its vertical form, in a font without the feature `vert`. -/
  hasVerticalForms : Bool := false
  /-- Whether a subscript Ro of Khmer goes before the base only as the first one and behind one other subscript at most. -/
  hasOneRo : Bool := false
  /-- Marks above a letter of Thai that the ring of Sara Am goes below, besides the tone marks that the page names. -/
  amPasses : CodeRanges := []
  /-- Whether of the parts of a syllable of Khmer that stand before the base the later ones go first. The page has the vowel sign before a subscript Ro, whatever their order is. -/
  isLastKhmerFirst : Bool := false
  /-- Whether each part of a syllable of Khmer behind the base can have the forms below, above and behind it. The page gives each the one of its place. -/
  hasAllKhmerForms : Bool := false
  /-- For scripts of the Universal engine by their names in small letters: which kinds of clusters are part of a word, where each cluster has the form of its place in it. -/
  joins? : String → Option (String → Bool) := fun _ => none
  /-- After how many clusters behind one with a dotted circle another one gets none (`Circles.period?`). -/
  circlePeriod? : Option Nat := none
  /-- What a space that the font lacks is: a glyph for `U+0020` with a width of its own; and `U+2010` stands for a `U+2011` that the font lacks. -/
  replacesSpaces : Bool := false
  /-- The direction in which a text is laid out whose line goes in another one, by its characters: the line is turned then. -/
  turnedInto? : Database → (script : String) → List Nat → Direction → Option Direction := fun _ _ _ _ => none
  /-- The lines in which a character that has a mirrored one is asked for as that. -/
  mirrors : Direction → Bool := (· = .rightToLeft)
  /-- By the name of a model: whether letters with marks are asked for together only in a font whose feature `mark` doesn't place the marks. -/
  joinsUnlessMarked : String → Bool := fun _ => false
  /-- Whether `U+034F` hides from lookups when the marks around it are in their canonical order without it. -/
  hidesIdleJoiners : Bool := false
  /-- By the name of a model: whether marks have their own widths while `GPOS` goes over a text, and lose them only then, with whatever was added. -/
  marksLoseWidthsLate : String → Bool := fun _ => false
  /-- Whether all parts of a mark that is stretched over a word stay in front of the word, in the middle over it when they are wider. By the page the last one goes behind it
  (`script-syriac#stretching-glyph-decomposition`). -/
  stretchesInFront : Bool := false
  /-- Whether glyphs of a vertical line are drawn from their vertical origins: half of the width beside their own, and as far below as `VORG`, `vmtx` or, without these, the middle of the line of `vhea` or `hhea` says. -/
  hasVerticalOrigins : Bool := false
  /-- By the name of a model: how a mark that `GPOS` has no feature `mark` for is put on its letter, by its place (`placeOfMark`). -/
  placesMarks : String → Bool := fun _ => false
  /-- Whether marks go back by their own width where they lose it, in a font without `GPOS`: their glyphs are drawn to stand before the pen. -/
  marksGoBack : Bool := false
  /-- Which characters have the glyphs of marks in a font without `GDEF`. -/
  isMark : Database → Nat → Bool := isMarkOf
  /-- Whether a tone mark of Hangul stands before its syllable, or behind it when it has no width, on a dotted circle where it has none. -/
  hasHangulTones : Bool := false
  /-- Digits on both sides of `U+2044` that have the features of a fraction without anybody's asking. The page leaves that to the application (`features_fj#tag-frac`). -/
  hasFractions : Bool := false
  composition : Composition := .kept
  /-- Pairs that Unicode excludes from composition (D112) and that are still made one. -/
  composesExcluded : Nat → Bool := fun _ => false
  marks? : Option MarkOrder := none
  /-- The first two for each model by its name (`Shaper.name`). -/
  compositions : String → Composition := fun _ => .kept
  excluded : String → Nat → Bool := fun _ _ => false
  staysWhole : Nat → Bool := fun _ => false
  /-- Tags that are looked for before those that OpenType registers, by the name of a script in small letters: they are for the Universal engine. -/
  newerTags : List (String × String) := []
  /-- Models that only fonts with a tag of the script itself get; one that has just `DFLT` is shaped with the standard model. -/
  needsOwnTag : List String := []
  /-- Tags that are looked for behind all others and before `DFLT` is missed. -/
  otherTags : List String := []
  /-- Models in which a mark without a base stands on a dotted circle. The pages have that for each script with marks. -/
  hasCircles : String → Bool := fun _ => true
  /-- Whether marks without a base stand on nothing in a font that has no dotted circle. By the pages they stand on the glyph for missing characters then (`script-arabic#handling-invalid-combining-marks/5`). -/
  needsCircle : Bool := false
  /-- How many characters around a text count for the forms of its letters. OpenType has no such number. -/
  mostAround : Nat := 1000
  /-- Whether one circle is the base of all signs behind it that a letter could have. The pages give each sign without a letter a circle of its own (`script-use#defective-clusters`). -/
  sharesCircles : Bool := false
  /-- By the name of a model: what a cluster is, in the notation of the pages and in the place of what the page says, and characters that have other classes than the page gives them. -/
  clusters : String → List (String × Fonts.Script.Pattern) := fun _ => []
  classes : String → NamedClasses := fun _ => []
  /-- By the name of a model: the classes of characters that miss a letter when no cluster begins with them, if these are not all marks (`Circles.signs`). -/
  signs : String → List String := fun _ => []
  /-- The classes of a dotted circle that the engine puts into a text, if they are others than those of `U+25CC` itself. -/
  circle : String → List String := fun _ => []
  /-- What an engine does otherwise than the page of an Indic script, by the script's tag in small letters. -/
  indic : String → Fonts.Script.Indic.Indic → Fonts.Script.Indic.Indic := fun _ own => own
  /-- By the name of a model: characters that are asked of the font whole though they have a canonical mapping. -/
  whole : String → List Nat := fun _ => []
  /-- Whether of several vowels before a base the last one goes to the front. The pages say that they go before the base, and nothing of their order. -/
  isLastVowelFirst : Bool := false
  /-- Whether a mark at the very start of a paragraph stands on a dotted circle in every script (`TextOptions.isAtStart`). The pages of some scripts say nothing of a mark without a letter. -/
  hasCircleAtStart : Bool := false
  /-- Models in which `U+25CC` comes into the text before the last character of a sequence that `script-use` forbids (`script-use#independent-vowel-iv-plus-dependent-vowel-constraints-dv/2`),
  whatever that character is. The page has the list for the Universal engine, and there a cluster ends before that character. -/
  circlesForForbidden : List String := []
deriving Inhabited

namespace MarkOrder

/-- The number by which a mark is put in order; 0 is none. -/
def number (o : MarkOrder) (db : Database) (c : Nat) : Nat :=
  if o.last.contains c then 254
  else match o.own.find? (·.1 = c) with
    | some (_, own) => own
    | none =>
      let class_ := db.canonicalCombiningClass c
      ((o.classes.find? (·.1 = class_)).map (·.2)).getD class_

/-- One mark is put among those before it that are in their order: behind all with the same number or a lower one. `done` has the last one first. -/
def put {α : Type} (number : α → Nat) (x : α) : (done : List α) → List α
  | y :: rest => if number x < number y then y :: put number x rest else x :: y :: rest
  | [] => [x]

/-- UAX #53, 3.2, for marks that are in order: those with class 33 go to the front; then those of its list that begin the ones with class 230, before them; and then those that begin the ones with class 220, before all. -/
def arabic {α : Type} (o : MarkOrder) (db : Database) (charOf : α → Nat) (marks : List α) : List α :=
  let class_ (x : α) : Nat := db.canonicalCombiningClass (charOf x)
  let toFront (is : α → Bool) (marks : List α) : List α := marks.filter is ++ marks.filter (!is ·)
  let start (own : Nat) (marks : List α) : List α :=
    let before := marks.takeWhile (class_ · ≠ own)
    let moved := (marks.drop before.length).takeWhile fun x => class_ x = own && o.arabicList db (charOf x)
    moved ++ before ++ marks.drop (before.length + moved.length)
  start 220 (start 230 (toFront (class_ · = 33) marks))

/-- The marks of a text in the order that the font sees: each run of characters that have a number, by these (the Unicode Standard, D109, with other numbers), and in Arabic as UAX #53 has it. -/
def sort {α : Type} (o : MarkOrder) (db : Database) (isArabic : Bool) (charOf : α → Nat) (text : List α) : List α := go text.length text
where
  number_ (x : α) : Nat := o.number db (charOf x)
  go : (left : Nat) → List α → List α
    | 0, text => text
    | _, [] => []
    | left + 1, x :: rest =>
      if number_ x = 0 then x :: go left rest
      else
        let run := x :: rest.takeWhile (number_ · ≠ 0)
        let after := rest.drop (run.length - 1)
        let run := if run.length > o.most then run else (run.foldl (fun done x => put number_ x done) []).reverse
        (if isArabic && o.hasArabicOrder && run.length ≤ o.most then o.arabic db charOf run else run) ++ go left after

end MarkOrder

/-- The canonical mapping of a character: to one other, or to two (D62). Syllables of Hangul are the shaping engine's own (`script-hangul#analyze-the-syllables`). -/
def mappingOf (db : Database) (c : Nat) : List Nat := if (Hangul.index? c).isSome then [] else match db.mapping? false c with | some parts => parts | none => []

/-- The character that two make by Unicode's composition (D114, D117), if there is one, and by the pairs that the profile adds. -/
def compositeOf (db : Database) (p : Profile) (a b : Nat) : Option Nat :=
  match (if (Hangul.compose? a b).isSome then none else db.composite? a b) with
  | some c => some c
  | none =>
    -- an excluded one still has its mapping
    (excluded.find? fun c => p.composesExcluded c && mappingOf db c = [a, b]) <|> (inOrder.find? fun (x, y, c) => x = a && y = b && p.composesExcluded c).map (·.2.2)
where
  /-- Shin with two points in the order that these have for fonts: the one that makes it Shin or Sin first. -/
  inOrder : List (Nat × Nat × Nat) := [(0xFB2A, 0x05BC, 0xFB2C), (0xFB2B, 0x05BC, 0xFB2D)]
  /-- The characters of Hebrew and Bengali that Unicode excludes and engines compose: they are looked for among all of their blocks. -/
  excluded : List Nat := List.range' 0xFB1D 50 ++ [0x09DC, 0x09DD, 0x09DF]

/-- One character in the parts that the font has: the shortest beginning that it has a glyph for, and behind it the last parts, one after the other. Nothing when it has none of them. -/
def inParts (db : Database) (glyphOf : Nat → Option Nat) : (depth : Nat) → (c : Nat) → Option (List (Nat × Nat))
  | 0, _ => none
  | depth + 1, c => match mappingOf db c with
    | [one] => match inParts db glyphOf depth one with
      | some parts => some parts
      | none => (glyphOf one).map fun g => [(one, g)]
    | [a, b] => do
      let g ← glyphOf b
      match inParts db glyphOf depth a with
      | some parts => return parts ++ [(b, g)]
      | none => return [(a, ← glyphOf a), (b, g)]
    | _ => none

/-- For each character whether it is a `U+034F` between marks that are in their order without it, or in front of a letter or at an end. -/
def idleJoiners (o : MarkOrder) (db : Database) (text : Array Nat) : Array Bool := (Array.range text.size).map fun k =>
  text[k]? == some 0x034F &&
    let number (c? : Option Nat) : Nat := (c?.map (o.number db)).getD 0
    let before := number (text[k - 1]?.filter fun _ => k > 0)
    let after := number text[k + 1]?
    k = 0 || after = 0 || before ≤ after

/-- A text as the characters that the font is asked for, by the choices of an engine: taken apart, with its marks in order, and put together again.

A letter that no mark follows is asked for as it is, if the engine does not go through parts. In a text with marks on it, characters are taken apart first, so that a mark finds its place among the parts. -/
def normalized (db : Database) (p : Profile) (isArabic : Bool) (glyphOf : Nat → Option Nat) (classOf : (glyph c : Nat) → Nat) (text : List Item) : List Item :=
  if p.composition = .kept then sorted text else recomposed (idle (sorted (go text.length text)))
where
  /-- Which `U+034F` between marks have nothing to keep: these go on hiding from lookups, and the others are seen. -/
  idle (text : List Item) : List Item := match p.hidesIdleJoiners, p.marks? with
    | true, some o =>
      let own := idleJoiners o db (text.map (·.char)).toArray
      text.zipIdx.map fun (x, k) => if x.char = 0x034F && !own.getD k true then { x with veil := .hiddenInPositions } else x
    | _, _ => text
  isMark (x : Item) : Bool := isMarkOf db x.char
  sorted (text : List Item) : List Item := match p.marks? with
    | some o => o.sort db isArabic (·.char) text
    | none => text
  /-- In parts, or as it is. A character with a variation selector behind it stays what it is with that. -/
  apart (x : Item) : List Item := match if x.cluster < x.last || p.staysWhole x.char then none else inParts db glyphOf 4 x.char with
    | some parts => parts.map fun (char, glyph) => { x with char, glyph, class_ := classOf glyph char }
    | none => [x]
  /-- As it is where the font has it, and else in parts. -/
  whole (x : Item) : List Item := if x.glyph ≠ 0 then [x] else apart x
  go : (left : Nat) → List Item → List Item
    | 0, text => text
    | _, [] => []
    | left + 1, x :: rest =>
      let marks := rest.takeWhile isMark
      let own := if p.composition = .preferred && marks.isEmpty then whole x else (x :: marks).flatMap apart
      own ++ go left (rest.drop marks.length)
  /-- Whether two characters may be put together again. -/
  mayJoin (a : Item) : Bool := !(p.composition = .signsInParts && isMark a)
  recomposed (text : List Item) : List Item := (text.foldl step ([], [])).1.reverse
  /-- `done` has what is there, the last one first, and `between` the numbers of the marks since the last letter. -/
  step (now : List Item × List Nat) (x : Item) : List Item × List Nat :=
    let (done, between) := now
    let number := (p.marks?.getD {}).number db x.char
    let starter := done.drop between.length
    let isBlocked := between.any fun n => n = 0 || n ≥ number
    match starter with
    | a :: before =>
      if isMark x && !isBlocked && mayJoin a then match compositeOf db p a.char x.char with
        | some c => match glyphOf c with
          | some glyph => (done.take between.length ++ { a with char := c, glyph, class_ := classOf glyph c, cluster := min a.cluster x.cluster, last := max a.last x.last } :: before, between)
          | none => add done between number x
        | none => add done between number x
      else add done between number x
    | [] => add done between number x
  add (done : List Item) (between : List Nat) (number : Nat) (x : Item) : List Item × List Nat :=
    if number = 0 then (x :: done, []) else (x :: done, number :: between)

/-- Which space or hyphen another character is asked of the font as when it lacks that. -/
def standsFor (c : Nat) : Option Nat :=
  if c = 0x2011 then some 0x2010
  else if [0x00A0, 0x202F, 0x205F, 0x3000].contains c || (0x2000 ≤ c && c ≤ 0x200A) then some 0x0020
  else none

/-- The characters of Unicode for vertical forms, by those that they stand for. Some of the characters with such a mapping are left out, for they stand for what has another form in every font, such as commas. -/
def verticalForms : List (Nat × Nat) := [
  (0x2013, 0xFE32), (0x2014, 0xFE31), (0x2025, 0xFE30), (0x2026, 0xFE19), (0x3001, 0xFE11), (0x3002, 0xFE12), (0x3008, 0xFE3F), (0x3009, 0xFE40), (0x300A, 0xFE3D), (0x300B, 0xFE3E),
  (0x300C, 0xFE41), (0x300D, 0xFE42), (0x300E, 0xFE43), (0x300F, 0xFE44), (0x3010, 0xFE3B), (0x3011, 0xFE3C), (0x3014, 0xFE39), (0x3015, 0xFE3A), (0x3016, 0xFE17), (0x3017, 0xFE18)]

/-- Where a mark stands at its letter when nothing in the font says it: a number of a canonical combining class. Some have another one than Unicode's: signs of Hebrew and Arabic have those of the place where
they stand, and those of Thai and Lao without a class one of their own. -/
def placeOfMark (db : Database) (c : Nat) : Nat :=
  let own := db.canonicalCombiningClass c
  if [0x0E31, 0x0E34, 0x0E35, 0x0E36, 0x0E37, 0x0E47, 0x0E4C, 0x0E4D, 0x0E4E].contains c then 232
  else if c = 0x0E3A then 222
  else if [0x0EB1, 0x0EB4, 0x0EB5, 0x0EB6, 0x0EB7, 0x0EBB, 0x0ECC, 0x0ECD].contains c then 230
  else if c = 0x0EBC then 220
  else if c = 0x0F39 || c = 0x0FC6 then 0
  else match own with
    | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 20 | 22 | 29 | 32 | 118 | 129 | 132 => 220
    | 23 => 214
    | 24 | 107 => 232
    | 25 | 19 => 228
    | 26 | 27 | 28 | 30 | 31 | 33 | 34 | 35 | 36 | 122 | 130 => 230
    | 103 => 222
    | n => n

/-- A box around a glyph. -/
structure Box where
  left : Rat
  bottom : Rat
  right : Rat
  top : Rat
deriving Repr, Inhabited

/-- The place of a mark by the boxes of it and its letter, whose origin is at 0: the box of the letter with this mark in it, and where the mark goes. `gap` is the space between the two; marks that hang on
the letter have none. Those above it and below it come one over the other, the later ones farther away. A mark that would come down to stand above a low letter comes half of the way, and one never goes up to
stand below a letter. `isBackward` says where the two letters of a double mark stand. -/
def besideLetter (place : Nat) (gap : Rat) (isBackward : Bool) (letter mark : Box) : Box × (Rat × Rat) :=
  -- places are whole units, and a half is cut off
  let half (x : Rat) : Rat := if x < 0 then (x / 2).ceil else (x / 2).floor
  let x := match place with
    | 233 | 234 => (if isBackward then letter.left else letter.right) - half (mark.right - mark.left) - mark.left
    | 200 | 218 | 228 => letter.left - mark.left
    | 216 | 222 | 232 => letter.right - mark.right
    | _ => letter.left + half (letter.right - letter.left - (mark.right - mark.left)) - mark.left
  if [202, 218, 220, 222, 233].contains place then
    let y := min 0 ((if place = 202 then letter.bottom else letter.bottom - gap) - mark.top)
    ({ letter with bottom := y + mark.bottom }, (x, y))
  else if [214, 216, 228, 230, 232, 234].contains place then
    let up := (if place = 214 || place = 216 then letter.top else letter.top + gap) - mark.bottom
    let y := if up < 0 then up + half (-up) else up
    ({ letter with top := y + mark.top }, (x, y))
  else (letter, (x, 0))

/-- The width of a space that a font lacks, in units: a part of an em, or the width of the first digit or the first stop that the font has, or half of the space that it has. -/
def spaceWidth? (unitsPerEm : Nat) (own : Rat) (widthOf? : Nat → Option Rat) (c : Nat) : Option Rat :=
  let part (n : Nat) : Option Rat := some (((unitsPerEm + n / 2) / n : Nat) : Rat)
  match c with
  | 0x2000 | 0x2002 => part 2
  | 0x2001 | 0x2003 | 0x3000 => part 1
  | 0x2004 => part 3 | 0x2005 => part 4 | 0x2006 => part 6 | 0x2009 => part 5 | 0x200A => part 16
  | 0x205F => some ((unitsPerEm * 4 / 18 : Nat) : Rat)
  | 0x202F => some ((own / 2).floor : Int)
  | 0x2007 => (List.range 10).findSome? fun k => widthOf? (0x30 + k)
  | 0x2008 => (widthOf? 0x2E).or (widthOf? 0x2C)
  | 0x00A0 => some own
  | _ => none

/-- Which characters of a text are digits of a fraction, or its slash: the digits right before and right behind each `U+2044`, or another one of `slashes`. The digits between two slashes are of the first fraction, and the second
slash has nothing before it then, or with `sharesDigits` they are of both.
[`features_ae#tag-dnom/4,6`, `features_fj#tag-frac/7,8`, `features_ko#tag-numr/4,7`] -/
def fractionParts (isDigit : Nat → Bool) (text : Array Nat) (slashes : List Nat := [0x2044]) (sharesDigits : Bool := false) : Array (List String) := Id.run do
  let mut out := Array.replicate text.size []
  let mut stop := 0
  for k in [0 : text.size] do
    if !text[k]?.any slashes.contains then continue
    let before := ((List.range' stop (k - stop)).reverse.takeWhile fun i => text[i]?.any isDigit)
    let after := ((List.range' (k + 1) (text.size - k - 1)).takeWhile fun i => text[i]?.any isDigit)
    if before.isEmpty || after.isEmpty then continue
    out := before.foldl (fun out i => out.modify i fun own => own ++ ["frac", "numr"].filter (!own.contains ·)) out
    out := after.foldl (fun out i => out.set! i ["frac", "dnom"]) out
    out := out.set! k ["frac"]
    stop := if sharesDigits then k + 1 else k + 1 + after.length
  return out

end Fonts.Layout
