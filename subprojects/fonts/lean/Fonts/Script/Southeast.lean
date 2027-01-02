import Fonts.Script.Simple

/-!
# Myanmar, Buginese, Javanese, Sinhala and Tibetan

What their pages say (`script-myanmar`, `script-buginese`, `script-javanese`, `script-sinhala`, `script-tibetan`): the classes of characters,
which sequences of them are clusters, how the glyphs of one are put in order, and the stages of features. The pages write the clusters in one
notation; where a star is lost in the text of a page, its words say how often something can be there.

The pages about Buginese and Javanese say that these scripts have the Universal engine now (`script-buginese#/5`,
`script-javanese#introduction/8`), which is in `Fonts.Script.Universal`; here is what they describe themselves.
-/

namespace Fonts.Script

open Layout Unicode Pattern

/-- The classes of a page for a character, and what the pages say in words: white space, and all other characters that belong to no
script.
[`script-buginese#analyzing-the-characters/9`, `script-javanese#analyzing-the-characters/9,13`] -/
def pageClasses (db : Database) (classes : NamedClasses) (c : Nat) : List String :=
  match classes.of c with
  | [] => match db.generalCategory c with
    | .Zs => ["WS"]
    | .Mn | .Mc | .Me => []
    | _ => if c = 0x200B then ["WS"] else ["O"]
  | own => own

/-- The vowels before the base of a cluster in the opposite order, each with the variation selector behind it. -/
def lastVowelFirst (part : List Item) : List Item := go part.length part
where
  isVowel (x : Item) : Bool := x.classes.contains "VPre"
  /-- The vowels at the start of a list, the last one first, and what is behind them. -/
  vowels : (left : Nat) → List Item → (done : List Item) → List Item × List Item
    | 0, part, done => (done, part)
    | left + 1, x :: rest, done =>
      if !isVowel x then (done, x :: rest)
      else match rest with
        -- the selector goes with its vowel, and so it has its class, too
        | y :: others => if y.classes.contains "VS" then vowels left others (x :: { y with classes := "VPre" :: y.classes } :: done) else vowels left rest (x :: done)
        | [] => (x :: done, [])
    | _, [], done => (done, [])
  go : (left : Nat) → List Item → List Item
    | 0, part => part
    | _, [] => []
    | left + 1, x :: rest =>
      if isVowel x then let (own, others) := vowels (left + 1) (x :: rest) []; own ++ go left others else x :: go left rest

/-- A text cut into clusters, with a place for a circle in those that begin with a mark. `most` is 31 where a page says that a longer one is cut (`script-buginese#analyzing-the-characters`).
[`script-buginese#analyzing-the-characters/2,10`, `script-buginese#handling-invalid-combining-marks/1`, `script-buginese#reordering-pre-base-vowels-vpre/1`,
`script-javanese#analyzing-the-characters/2,10,14`, `script-javanese#handling-invalid-combining-marks/1`, `script-javanese#reordering-pre-base-vowels-vpre/1`,
`script-myanmar#analyzing-the-characters/2,21`, `script-myanmar#handling-invalid-combining-marks/1`, `script-sinhala#analyzing-the-characters/2`,
`script-sinhala#handling-invalid-combining-marks/1`, `script-tibetan#analyzing-the-text/3`, `script-tibetan#cluster-analysis/1,7`, `script-tibetan#handling-invalid-combining-marks/1`,
`script-tibetan#reordering-characters/1`, `script-tibetan#shaping-engine/7`] -/
def clustered (db : Database) (classesOf : Array Nat → Array (List String)) (kinds : List (String × Pattern)) (most : Nat) (circles : Circles) (b : Buffer) (beginning : List Nat → Nat := fun _ => 0) :
    Buffer :=
  let characters := b.items.map (·.char)
  let names := (classesOf characters).zipWith (fun own c => circles.classesOf (fun _ => own) c) characters
  let kinds := if circles.kinds.isEmpty then kinds else circles.kinds
  let cutting : Cutting := {
    first := fun k circle? => Cutting.byKinds kinds names ["GB"] k circle? most
    isSign := fun k => characters[k]?.any (isMark db)
    circle := ["GB"]
    beginning := fun k => beginning (characters.extract k (k + 3)).toList }
  { b with items := numbered cutting circles ((b.items.zip names).map fun (x, own) => { x with classes := own }) }

/-- The circles of a text, and each cluster in its order. -/
def ordered (order : List Item → List Item) (circles : Circles) (s : Substitutions) (b : Buffer) : Read Buffer :=
  let order := if circles.isLastVowelFirst then order ∘ lastVowelFirst else order
  .ok { b with items := ((syllables (circled ["GB"] circles s.definitions b.items)).flatMap order).toArray }

def inClass (class_ : String) (x : Item) : Bool := x.classes.contains class_

/-- Some glyphs in front of the others, all in the order that they have. -/
def toFront (is : Item → Bool) (part : List Item) : List Item := part.filter is ++ part.filter (!is ·)

/-! ## Myanmar -/

namespace Myanmar

/-- The first letters of a kinzi, which are followed by Asat and a virama (`script-myanmar#analyzing-the-characters`). -/
def kinziLetters : List Nat := [0x1004, 0x101B, 0x105A]

/-- How many characters of a text are the kinzi at its start. -/
def kinziLength (characters : List Nat) : Nat := match characters with
  | a :: b :: c :: _ => if kinziLetters.contains a && b = 0x103A && c = 0x1039 then 3 else 0
  | _ => 0

/-- The classes of characters, with the three that make a kinzi.
[`script-myanmar#analyzing-the-characters/20`] -/
def classesOf (db : Database) (characters : Array Nat) : Array (List String) := Id.run do
  let mut names := characters.map (pageClasses db Scripts.Myanmar.classes)
  for k in [0 : characters.size] do
    if characters[k]?.any kinziLetters.contains && characters[k + 1]? == some 0x103A && characters[k + 2]? == some 0x1039
        && (names.getD (k + 3) []).any (["C", "IV", "D", "GB"].contains ·) then
      names := ((names.modify k ("K1" :: ·)).modify (k + 1) ("K2" :: ·)).modify (k + 2) ("K3" :: ·)
  return names

/-- The three kinds of clusters (`script-myanmar#well-formed-clusters`).
[`script-myanmar#well-formed-clusters/3-5,7-10,12-16`] -/
def kinds : List (String × Pattern) := [
  ("simple", pattern "<P | S | R | WJ | WS | O | D0>"),
  ("halant", pattern "[K1 K2 K3] <C | IV | D | GB> [VS] (H <C | IV> [VS])* H"),
  ("complex", pattern "[K1 K2 K3] <C | IV | D | GB> [VS] (H <C | IV> [VS])* (As)* [MY [As]] [MR] [<MW [As] | [MW] MH [As]>] (VPre)* (VAbv)* \
    (VBlw)* (A)* [DB [As]] (VPst [MH] (As)* (VAbv)* (A)* [DB [As]])* (PT < [A] [DB] [As] | [As] [A] >)* (V)* [J]")]

/-- A cluster in its order (`script-myanmar#reordering-characters`, `script-myanmar#pathological-reordering-example`): the kinzi behind the
base, the medial Ra before it, the vowels that stand before the base at the start, and an Anusvara that comes after vowels below the base in
front of them.
[`script-myanmar#feature-tag-rphf/2`, `script-myanmar#reordering-characters/1-7`, `script-myanmar#shaping-engine/5`] -/
def order (part : List Item) : List Item :=
  let kinzi := if part.length > 3 then part.take (kinziLength (part.map (·.char))) else []
  let rest := part.drop kinzi.length
  match rest with
  | [] => part
  | base :: rest =>
    let vowels := rest.filter (inClass "VPre")
    let ra := rest.filter (inClass "MR")
    let others := rest.filter fun x => !inClass "VPre" x && !inClass "MR" x
    vowels ++ ra ++ [base] ++ kinzi ++ anusvaras others
where
  /-- `VBlw … A …` with the Anusvaras first. -/
  anusvaras (part : List Item) : List Item := go part.length part
  go : Nat → List Item → List Item
    | 0, part => part
    | _, [] => []
    | fuel + 1, x :: rest =>
      if inClass "VBlw" x then
        let below := x :: rest.takeWhile (inClass "VBlw")
        let rest := rest.drop (below.length - 1)
        let signs := rest.takeWhile (inClass "A")
        signs ++ below ++ go fuel (rest.drop signs.length)
      else x :: go fuel rest

/-- Myanmar (`script-myanmar#shaping-engine`, `script-myanmar#apply-opentype-gsub-features`, `script-myanmar#apply-opentype-gpos-features`): the
basic features one by one on a cluster, `rphf` for a kinzi (`script-myanmar#feature-tag-rphf/5`), then those of presentation together over
the text, and all that position glyphs.
[`script-myanmar#analyzing-the-characters/5,6`, `script-myanmar#apply-opentype-gpos-features/1,2`, `script-myanmar#apply-opentype-gsub-features/1,4,5,21`, `script-myanmar#features/2,3`,
`script-myanmar#shaping-engine/6,7`] -/
def model (db : Database) : Model where
  prepare circles _ b := .ok (clustered db (classesOf db) kinds (if circles.kinds.isEmpty then 31 else b.items.size + 1) circles b kinziLength)
  stages := .order :: .apply early true :: each ["rphf", "pref", "blwf", "pstf"] true ++ [.rest ["pres", "abvs", "blws", "psts"]]
  orders := [ordered order]
  features := Scripts.Myanmar.features
  positioning := positions Scripts.Myanmar.features

end Myanmar

/-! ## Buginese and Javanese -/

namespace Buginese

/-- The combining grapheme joiner, which the page's own example has between two vowels: "the run of code points represents a single cluster"
(`script-buginese#reordering-pre-base-vowels-vpre`). It stands behind any part of a cluster and goes with what is before it. -/
def joiner : Nat := 0x034F

/-- The two kinds of clusters (`script-buginese#analyzing-the-characters`), with that joiner.
[`script-buginese#analyzing-the-characters/15-22`] -/
def kinds : List (String × Pattern) := [
  ("simple", pattern "<S | R | WS | O | J | WJ>"),
  ("cluster", pattern "<C | GB> [VS] (CGJ)* (VPre (CGJ)*)* (VAbv (CGJ)*)* (VBlw (CGJ)*)* (VPst (CGJ)*)* [J]")]

/-- Vowels before the base go to the start of the cluster, as a block, each with the joiner behind it
(`script-buginese#reordering-pre-base-vowels-vpre`).
[`script-buginese#reordering-pre-base-vowels-vpre/2-4,7,8,10`] -/
def order (part : List Item) : List Item :=
  let (_, all) := part.foldl (init := (false, ([] : List (Bool × Item)))) fun (isMoved, done) x =>
    let isMoved := inClass "VPre" x || isMoved && x.char = joiner
    (isMoved, (isMoved, x) :: done)
  let all := all.reverse
  (all.filter (·.1)).map (·.2) ++ (all.filter (!·.1)).map (·.2)

/-- Buginese (`script-buginese#how-the-buginese-shaping-engine-works`): `locl` on a cluster
(`script-buginese#apply-opentype-gsub-features-for-localized-forms-and-basic-shaping-forms`), all others together over the text
(`script-buginese#apply-opentype-gsub-features-for-presentation-forms`), and then the features of `GPOS`
(`script-buginese#apply-opentype-gpos-features`).
[`script-buginese#apply-opentype-gpos-features/1,2`, `script-buginese#apply-opentype-gsub-features-for-localized-forms-and-basic-shaping-forms/1,3`,
`script-buginese#apply-opentype-gsub-features-for-presentation-forms/1`, `script-buginese#features-of-the-buginese-script/2,3`] -/
def model (db : Database) : Model where
  prepare circles _ b := .ok (clustered db (·.map fun c => if c = joiner then ["CGJ"] else pageClasses db Scripts.Buginese.classes c) kinds 31 circles b)
  stages := [.order, .apply (early.filter (· ≠ "ccmp")) true, .rest ["ccmp", "rlig", "liga", "clig", "calt"]]
  orders := [ordered order]
  features := Scripts.Buginese.features
  positioning := positions Scripts.Buginese.features

end Buginese

namespace Javanese

/-- The three kinds of clusters (`script-javanese#analyzing-the-characters`). The words of the page have the vowels behind the base after
those below it, and its notation leaves them out.
[`script-javanese#analyzing-the-characters/19-21,23-26,28,29`] -/
def kinds : List (String × Pattern) := [
  ("simple", pattern "<IV | P | D | S | R | WS | O | WJ>"),
  ("halant", pattern "<C | GB> [VS] [N] (H C [VS] [N])* H"),
  ("complex", pattern "<C | GB> [VS] [N] (H C [VS] [N])* [MR] [MY] (VPre)* (VAbv)* (VBlw)* (VPst)* (M)* [J]")]

/-- Vowels before the base go to the start of the cluster, and the medial Ra stays where it is
(`script-javanese#reordering-pre-base-vowels-vpre`).
[`script-javanese#reordering-pre-base-vowels-vpre/2-4`] -/
def order : List Item → List Item := toFront (inClass "VPre")

/-- The medial Ra goes before the base when `pref` made its form for there, one glyph (`script-javanese#reorder-medial-ra/4,5`). A ligature
with it is a mark on the base, and stays (`script-javanese#reorder-medial-ra/7`).
[`script-javanese#reorder-medial-ra/1-3,6`, `script-javanese#reordering-pre-base-vowels-vpre/11`] -/
def orderRa (part : List Item) : List Item :=
  let isForm (x : Item) : Bool := inClass "MR" x && inClass "pref" x && x.components = 1 && x.class_ ≠ Gdef.GlyphClass.markGlyph
  let vowels := part.takeWhile (inClass "VPre")
  vowels ++ toFront isForm (part.drop vowels.length)

/-- Javanese (`script-javanese#how-the-javanese-shaping-engine-works`,
`script-javanese#apply-opentype-gsub-features-for-localized-forms-and-basic-shaping-forms`,
`script-javanese#apply-opentype-gsub-features-for-presentation-forms`, `script-javanese#apply-opentype-gpos-features`).
[`script-javanese#apply-opentype-gpos-features/1,2`, `script-javanese#apply-opentype-gsub-features-for-localized-forms-and-basic-shaping-forms/1,3`,
`script-javanese#apply-opentype-gsub-features-for-presentation-forms/1`, `script-javanese#features-of-the-javanese-script/2,3`] -/
def model (db : Database) : Model where
  prepare circles _ b := .ok (clustered db (·.map (pageClasses db Scripts.Javanese.classes)) kinds 31 circles b)
  stages := .order :: .apply (early.filter (· ≠ "ccmp")) true :: each ["pref", "abvf", "blwf", "pstf"] true ++
    [.order, .rest ["pres", "abvs", "blws", "psts", "ccmp", "rlig", "liga", "clig", "calt"]]
  orders := [ordered order, fun _ => inEach orderRa]
  features := Scripts.Javanese.features
  positioning := positions Scripts.Javanese.features

end Javanese

/-! ## Sinhala -/

namespace Sinhala

/-- Vowel signs in two parts (`script-sinhala#processing-split-matras`), and the part that goes before the base.
[`script-sinhala#processing-split-matras/2,3`] -/
def splitMatras : List Nat := [0x0DDA, 0x0DDC, 0x0DDD, 0x0DDE]
def firstPart : Nat := 0x0DD9
/-- Vowel signs that stand before the base. -/
def before : List Nat := [0x0DD9, 0x0DDB]

/-- The clusters of the page (`script-sinhala#analyzing-the-characters`): ligatures and semivowels with a virama and `U+200D`, letters that
touch with the two the other way round, and an independent vowel. Braces are up to eight times.
[`script-sinhala#analyzing-the-characters/10,11,13-15`, `script-sinhala#feature-tag-akhn/2,5`] -/
def kinds : List (String × Pattern) :=
  let n : Notation := { braces := .orNot 8 }
  [("ligatures", pattern "{C + H + ZWJ} + C + [<H | DV>] + [VM]" n), ("touching", pattern "{C + ZWJ + H} + C + [<H | DV>] + [VM]" n),
   ("vowel", pattern "IV + [VM]" n), ("other", pattern "O | WS")]

/-- The first part of a vowel sign in front of it. The font makes the second one of the sign itself, with `pstf`
(`script-sinhala#processing-split-matras/5`).
[`script-sinhala#processing-split-matras/1,4`, `script-sinhala#terms/30`] -/
def withFirstParts (glyphOf : Nat → Option Nat) (part : List Item) : List Item := part.flatMap fun x =>
  if splitMatras.contains x.char then match glyphOf firstPart with
    | some glyph => [{ x with char := firstPart, glyph }, x]
    | none => [x]
  else [x]

/-- Whether a list begins with some characters. -/
def begins (part : List Item) (characters : List Nat) : Bool := (part.take characters.length).map (·.char) = characters

/-- The letters at the start of a list that are one base glyph, or can become one: a letter and each that is joined to it by a virama with
`U+200D` before or after it, with the yansaya among them, which "fuses with a preceding base glyph". -/
def letters (part : List Item) : Nat := match part with
  | [] => 0
  | _ :: rest => 1 + go rest.length rest
where
  go : Nat → List Item → Nat
    | 0, _ => 0
    | fuel + 1, part => match part with
      | a :: b :: c :: rest =>
        if (inClass "H" a && inClass "ZWJ" b || inClass "ZWJ" a && inClass "H" b) && inClass "C" c then 3 + go fuel rest else 0
      | _ => 0

/-- A cluster in its order (`script-sinhala#reordering-characters`): signs before the base at the start, then the base with a yansaya after it,
then the repaya, and the rest. Ra, a virama, `U+200D` and Ya at the start can be a repaya on Ya and a yansaya on Ra, and the page doesn't say
which: here it is the first (`docs/open-points.md`).
[`script-sinhala#reordering-characters/1-4`, `script-sinhala#shaping-engine/3,10`] -/
def order (glyphOf : Nat → Option Nat) (part : List Item) : List Item :=
  let part := withFirstParts glyphOf part
  let left := part.filter (before.contains ·.char)
  let rest := part.filter (!before.contains ·.char)
  let repaya := if begins rest [0x0DBB, 0x0DCA, 0x200D] && (rest[3]?.any (inClass "C")) then rest.take 3 else []
  let rest := rest.drop repaya.length
  let base := letters rest
  left ++ rest.take base ++ repaya ++ rest.drop base

/-- Sinhala (`script-sinhala#shaping-engine`, `script-sinhala#apply-opentype-gsub-features`, `script-sinhala#shaping-features`,
`script-sinhala#apply-opentype-gpos-features`): each feature over the whole text, one after the other, and those of presentation together.
[`script-sinhala#analyzing-the-characters/5`, `script-sinhala#apply-opentype-gpos-features/1,2`, `script-sinhala#apply-opentype-gsub-features/1,3-5`, `script-sinhala#features/2,3`,
`script-sinhala#shaping-engine/4,5,11`, `script-sinhala#shaping-features/14`, `script-sinhala#terms/3`] -/
def model (db : Database) (glyphOf : Nat → Option Nat) : Model where
  prepare circles _ b := .ok (clustered db (·.map (pageClasses db Scripts.Sinhala.classes)) kinds (b.items.size + 1) circles b)
  stages := .order :: .apply early :: each ["akhn", "rphf", "vatu", "pstf"] ++ [.rest ["pres", "abvs", "blws", "psts"]]
  orders := [ordered (order glyphOf)]
  features := Scripts.Sinhala.features
  positioning := positions Scripts.Sinhala.features

end Sinhala

/-! ## Tibetan -/

namespace Tibetan

/-- The classes of the notation by those of the table (`script-tibetan#character-classifications`).
[`script-tibetan#character-classifications/4,5`, `script-tibetan#cluster-analysis/9`, `script-tibetan#syllable-structure/10,11`] -/
def classesOf (db : Database) (c : Nat) : List String :=
  let own := Scripts.Tibetan.classes.of c
  let has (name : String) : Bool := own.any fun one => (one.splitOn name).length > 1
  if has "(Lh)" then ["Lh"] else if has "(Ls)" then ["Ls"]
  else if has "(Va)" then ["Va"] else if has "(Vb)" then ["Vb"] else if has "(Vc)" then ["Vc"]
  else if has "(Ml)" then ["Ml"] else if has "(Md)" then ["Md"]
  else if has "(D)" then ["D"]
  else if has "Generic" then ["GB"]
  else if own.isEmpty then pageClasses db [] c else ["O"]

/-- A stack of letters or a digit with its marks (`script-tibetan#cluster-analysis`), of which it has one at most. A generic base can have the marks of both. Vowels of
several kinds can follow each other, as the page says of Sanskrit (`script-tibetan#reordering-characters`), so that they are not one of three
kinds but any number of any (`docs/open-points.md`).
[`script-tibetan#cluster-analysis/4-6,11`, `script-tibetan#reordering-characters/6`, `script-tibetan#terms/16`] -/
def kinds : List (String × Pattern) := [
  ("letters", pattern "<Lh | GB> (Ls)* (<Va | Vb | Vc>)* [Ml]"),
  ("digits", pattern "<D | GB> [Md]"),
  ("other", pattern "O | WS")]

/-- A stack in the order of the page (`script-tibetan#reordering-characters`): the head, the letters below it, `U+0F71`, the other vowels and a
virama, and the marks that change a vowel.
[`script-tibetan#analyzing-the-text/4`, `script-tibetan#reordering-characters/2,7-15`, `script-tibetan#shaping-engine/2,9`, `script-tibetan#syllable-structure/14`] -/
def order (part : List Item) : List Item := byPlace (part.map fun x => { x with place := placeOf x })
where
  placeOf (x : Item) : Nat :=
    if inClass "Lh" x || inClass "GB" x || inClass "D" x then 0
    else if inClass "Ls" x then 1
    else if x.char = 0x0F71 then 2
    else if inClass "Va" x || inClass "Vb" x || inClass "Vc" x || x.char = 0x0F84 then 3
    else 4

/-- Tibetan (`script-tibetan#shaping-engine`, `script-tibetan#shaping-with-otls`, `script-tibetan#shaping-features`,
`script-tibetan#positioning-glyphs-with-otls`, `script-tibetan#feature-tag-abvs-blws/10`).
[`script-tibetan#cluster-analysis/12`, `script-tibetan#feature-tag-abvs-blws/4,5,7`, `script-tibetan#features/2`, `script-tibetan#shaping-engine/10,11`,
`script-tibetan#shaping-with-otls/2,3,5-7`, `script-tibetan#terms/11`] -/
def model (db : Database) : Model where
  prepare circles _ b := .ok (clustered db (·.map (classesOf db)) kinds (b.items.size + 1) circles b)
  stages := .order :: .apply early true :: each ["abvs", "blws"] true ++ [.rest ["calt", "liga"]]
  orders := [ordered order]
  features := Scripts.Tibetan.features
  positioning := positions Scripts.Tibetan.features

/-- The marks between two syllables: a tsheg, one that does not break a line, and two others (`script-tibetan#word-analysis`). -/
def tshegs : List Nat := [0x0F0B, 0x0F0C, 0x0F34, 0x0FD2]
/-- Characters at which a syllable ends and no word does. -/
def joined : List Nat := [0x00A0, 0x0F0C, 0x202F, 0x2060, 0xFEFF]

def isLetter (db : Database) (c : Nat) : Bool := (classesOf db c).any (["Lh", "Ls", "Va", "Vb", "Vc", "Ml"].contains ·)

/-- Whether a syllable ends behind a character, and whether a word does, too (`script-tibetan#word-analysis`): that is where a line can be
broken, behind a tsheg and never behind a letter or a tsheg that does not break (`script-tibetan#line-breaks/2`). -/
def endsSyllable (db : Database) (c : Nat) : Bool := tshegs.contains c || !isLetter db c
def endsWord (db : Database) (c : Nat) : Bool := endsSyllable db c && !joined.contains c

end Tibetan

end Fonts.Script
