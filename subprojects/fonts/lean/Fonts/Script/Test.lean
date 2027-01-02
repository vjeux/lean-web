import Fonts.FileTest
import Fonts.Layout.Shape

/-!
# What becomes of texts in each script

A font is made for each case: a glyph for each character that the case needs, some more that only rules lead to, and the rules of `GSUB`. The
glyphs that come out say in which order the model put the characters, and which features each of them had. What the pages say of it is named
at each case.
-/

namespace Fonts.Script.Test

open Fonts.FileTest

/-! ## A font from its characters and its rules -/

/-- A rule: glyphs that become others. One becomes one or several, and several become one. -/
structure Rule where
  tag : String
  «from» : List Nat
  to : List Nat

/-- A coverage table of one glyph. -/
def covers (glyph : Int) : List UInt8 := words [1, 1, glyph]

/-- A lookup for a rule: single, multiple or ligature substitution. -/
def Rule.lookup (r : Rule) : List UInt8 :=
  let first : Int := r.«from».headD 0
  let to := r.to.map Int.ofNat
  match r.«from», r.to with
  | [_], [_] => words [1, 0, 1, 8] ++ words ([2, 8, 1] ++ to) ++ covers first
  | [_], _ => words [2, 0, 1, 8] ++ words ([1, ((10 + 2 * to.length : Nat) : Int), 1, 8, (to.length : Int)] ++ to) ++ covers first
  | _, _ =>
    let rest := (r.«from».drop 1).map Int.ofNat
    words [4, 0, 1, 8] ++ words ([1, ((16 + 2 * rest.length : Nat) : Int), 1, 8, 1, 4] ++ to ++ [((rest.length + 1 : Nat) : Int)] ++ rest) ++ covers first

/-- Parts one behind the other, with the offsets of them from a place on. -/
def offsets (start : Nat) (parts : List (List UInt8)) : List Int × List UInt8 :=
  parts.foldl (init := ([], [])) fun (places, data) part => (places ++ [((start + data.length : Nat) : Int)], data ++ part)

/-- The table `GSUB` or `GPOS` with some lookups, each with the tag of its feature, for one script and its default language. Lookups with one tag that follow each other are one feature. -/
def layoutTable (script : String) (rules : List (String × List UInt8)) : List UInt8 :=
  let tags := (rules.map (·.1)).eraseDups
  let scripts := words [1] ++ long (Tag.of script).code ++ words [8] ++ words [4, 0] ++
    words ([0, 0xFFFF, (tags.length : Int)] ++ (List.range tags.length).map Int.ofNat)
  let tables := tags.map fun tag =>
    let own := rules.zipIdx.filterMap fun (r, k) => if r.1 = tag then some (Int.ofNat k) else none
    words ([0, (own.length : Int)] ++ own)
  let (places, features) := offsets (2 + 6 * tags.length) tables
  let features := words [(tags.length : Int)] ++ ((tags.zip places).flatMap fun (tag, place) => long (Tag.of tag).code ++ words [place]) ++ features
  let (places, lookups) := offsets (2 + 2 * rules.length) (rules.map (·.2))
  let lookups := words ((rules.length : Int) :: places) ++ lookups
  words [1, 0, 10, 10 + scripts.length, 10 + scripts.length + features.length] ++ scripts ++ features ++ lookups

/-- The table `GSUB` with a lookup for each rule. -/
def gsub (script : String) (rules : List Rule) : List UInt8 := layoutTable script (rules.map fun r => (r.tag, r.lookup))

/-- A lookup of `GPOS` that makes a glyph wider. -/
def wider (glyph more : Int) : List UInt8 := words [1, 0, 1, 8] ++ words [1, 8, 4, more] ++ covers glyph

/-- One that changes the space between two glyphs. -/
def pair (first second more : Int) : List UInt8 := words [2, 0, 1, 8] ++ words [1, 18, 4, 0, 1, 12, 1, second, more] ++ covers first

/-- One that puts a point of a mark on a point of a letter, or of another mark. -/
def markOn (mark mx my letter x y : Int) (isOnMark : Bool := false) : List UInt8 :=
  words [if isOnMark then 6 else 4, 0, 1, 8] ++ words [1, 12, 18, 1, 24, 36] ++ covers mark ++ covers letter ++ words [1, 0, 6, 1, mx, my] ++ words [1, 4, 1, x, y]

/-- The characters of a font: the first one has glyph 1. -/
def cmap (characters : List Nat) : List UInt8 :=
  let own := (characters.zipIdx.map fun (c, k) => (c, k + 1)).mergeSort fun a b => a.1 ≤ b.1
  words [0, 1, 3, 10] ++ long 12 ++ words [12, 0] ++ long (16 + 12 * own.length) ++ long 0 ++ long own.length ++
    own.flatMap fun (c, glyph) => long c ++ long c ++ long glyph

/-- A font with these characters, some glyphs more, and rules for a script. `width` is that of each glyph, and else it is its number, tenfold.
`marks` are the first and the last glyph that the font calls marks, if it has classes. -/
def fontWith (script : String) (characters : List Nat) (more : Nat) (rules : List Rule) (width : Nat → Nat := (10 * ·)) (marks : Nat × Nat := (0, 0))
    (positions : List (String × List UInt8) := []) : ByteArray :=
  let count := characters.length + more + 1
  let classes := if marks.1 = 0 then [] else [("GDEF", words [1, 0, 12, 0, 0, 0, 2, 1, (marks.1 : Int), (marks.2 : Int), 3])]
  let positions := if positions.isEmpty then [] else [("GPOS", layoutTable script positions)]
  fontFile 0x00010000 (classes ++ positions ++ [
    ("GSUB", gsub script rules), ("cmap", cmap characters), ("head", headTable 1000 100), ("hhea", metricsHeader count),
    ("hmtx", words ((List.range count).flatMap fun (k : Nat) => [(width k : Int), 0])), ("maxp", words [0, 0x5000, (count : Int)])])

/-- The glyphs of a text, or nothing for a font that can't be read. -/
def shaped (data : ByteArray) (o : TextOptions) (text : List Nat) : Option (List Nat) :=
  (do (← Font.ofFile data).layout #[] text o : Read (List PlacedGlyph)).toOption.map fun line => line.map (·.glyph)

/-- What a text becomes, with glyphs by the number of their character in the list, from 1 on. -/
def becomes (script tag : String) (characters : List Nat) (more : Nat) (rules : List Rule) (text : List Nat) (o : TextOptions := {}) : Option (List Nat) :=
  shaped (fontWith tag characters more rules) { o with script } text

/-! ## Features of single glyphs -/

/-- spec 064 FR6: `init`, `medi`, `fina` and `isol` are for letters by how their characters join (`features_fj#tag-init/15`,
`features_fj#tag-fina/15`, `features_fj#tag-isol/19`, `features_ko#tag-medi/12`), and Latin letters never do. In Arabic each letter has the one of
its place. -/
def forms_only_where_letters_join : Bool :=
  let forms (a b : Nat) : List Rule := ["isol", "init", "medi", "fina"].zipIdx.map fun (tag, k) => ⟨tag, [a], [b + k]⟩
  becomes "Latn" "latn" [0x61, 0x62] 8 (forms 1 3 ++ forms 2 7) [0x61, 0x62, 0x61] = some [1, 2, 1] &&
  -- Beh, Beh, Beh and then one alone behind a space
  becomes "Arab" "arab" [0x628, 0x20] 4 (forms 1 3) [0x628, 0x628, 0x628, 0x20, 0x628] { direction := .leftToRight } = some [4, 5, 6, 2, 3]

#guard forms_only_where_letters_join

/-! ## Indic scripts -/

/-- Malayalam: Ka, Ra, a virama, the signs E and AA, and Na. -/
def malayalam : List Nat := [0x0D15, 0x0D30, 0x0D4D, 0x0D46, 0x0D3E, 0x0D28]

/-- spec 064 FR6: a Ra whose glyph `pref` made goes before the base (`script-malayalam#reorder-characters`), and one that `pref` left alone
stays where it is. A half form before the base stands before that Ra. -/
def a_ra_goes_before_the_base : Bool :=
  let of (rules : List Rule) := becomes "Mlym" "mlm2" malayalam 3 rules
  -- Ka, virama, Ra: glyph 7 is the Ra that goes before the base
  of [⟨"pref", [3, 2], [7]⟩] [0x0D15, 0x0D4D, 0x0D30] = some [7, 1] &&
  of [⟨"pref", [3, 2], [7]⟩] [0x0D28, 0x0D4D, 0x0D15, 0x0D4D, 0x0D30] = some [6, 3, 7, 1] &&
  of [⟨"pstf", [3, 2], [7]⟩] [0x0D15, 0x0D4D, 0x0D30] = some [1, 7]

#guard a_ra_goes_before_the_base

/-- spec 064 FR6: a sign before the base goes before the first half form at first, so that conjuncts can form, and in Malayalam right in
front of the main consonant in the end (`script-malayalam#reorder-characters`). -/
def a_sign_does_not_part_a_conjunct : Bool :=
  let ligature : Rule := ⟨"akhn", [1, 3, 1], [7]⟩
  let of (rules : List Rule) := becomes "Mlym" "mlm2" malayalam 3 rules
  of [ligature] [0x0D15, 0x0D4D, 0x0D15] = some [7] && of [ligature] [0x0D15, 0x0D4D, 0x0D15, 0x0D46] = some [4, 7] &&
  -- without a ligature the virama is seen, and the sign stands behind it
  of [] [0x0D28, 0x0D4D, 0x0D15, 0x0D46] = some [6, 3, 4, 1]

#guard a_sign_does_not_part_a_conjunct

/-- Odia: Ka, Ra, a virama, the signs I, U and AA. Devanagari: Ka, Ra, a virama, the sign I, Tta, Ya and U+200D. -/
def odia : List Nat := [0x0B15, 0x0B30, 0x0B4D, 0x0B3F, 0x0B41, 0x0B3E]
def devanagari : List Nat := [0x0915, 0x0930, 0x094D, 0x093F, 0x091F, 0x092F, 0x200D, 0x25CC, 0x2D, 0x20]

/-- spec 064 FR6: a reph after the main consonant passes over the signs that have its own place, and goes before those that come after it, or
before a consonant that didn't become one glyph with the main one (`script-oriya#reorder-characters/28,30`). -/
def a_reph_behind_signs : Bool :=
  let reph : Rule := ⟨"rphf", [2, 3], [7]⟩
  let of (rules : List Rule) := becomes "Orya" "ory2" odia 3 rules
  -- the sign I has the place of the reph, and U and AA come after it
  of [reph] [0x0B30, 0x0B4D, 0x0B15, 0x0B3F] = some [1, 4, 7] && of [reph] [0x0B30, 0x0B4D, 0x0B15, 0x0B41] = some [1, 7, 5] &&
  of [reph] [0x0B30, 0x0B4D, 0x0B15] = some [1, 7] &&
  -- the sign has its place before the letter below, and the reph goes right in front of that letter
  of [reph, ⟨"blwf", [3, 1], [8]⟩] [0x0B30, 0x0B4D, 0x0B15, 0x0B4D, 0x0B15, 0x0B3F] = some [1, 4, 7, 8] &&
  -- a font that has its rules for `orya` only has none that are used
  becomes "Orya" "orya" odia 3 [reph] [0x0B30, 0x0B4D, 0x0B15] = some [2, 3, 1]

/-- spec 064 FR6: `U+200D` behind a consonant with a virama shows its half form alone, and `U+200C` the virama
(`script-devanagari#effect-of-zwj-zwnj-and-nbsp-on-consonant-shaping`). A consonant behind a half form can have its form below
(`script-devanagari#below-base-form-of-consonant`). -/
def half_forms : Bool :=
  let of (rules : List Rule) (text : List Nat) := becomes "Deva" "dev2" (devanagari ++ [0x200C]) 4 rules text { removesInvisible := true }
  let half : Rule := ⟨"half", [1, 3], [12]⟩
  let below : Rule := ⟨"blwf", [3, 2], [13]⟩
  of [half] [0x0915, 0x094D, 0x200D] = some [12] && of [half] [0x0915, 0x094D] = some [1, 3] &&
  of [half] [0x0915, 0x094D, 0x0915] = some [12, 1] && of [half] [0x0915, 0x094D, 0x200C, 0x0915] = some [1, 3, 1] &&
  -- Tta, virama, Ra, virama, Ya, and without the Ya
  of [below] [0x091F, 0x094D, 0x0930, 0x094D, 0x092F] = some [5, 13, 3, 6] && of [below] [0x091F, 0x094D, 0x0930] = some [5, 13]

/-- spec 064 FR6: a virama behind a sign belongs to the consonant (`script-devanagari#reorder-characters`), and the sign I still goes before
it. A sign of the Vedas has no circle behind a letter (`script-devanagari#indic-clusters-are-subject-to-the-following-constraints/8`). A dash is
no consonant that a half form could join, but one can carry a sign. -/
def signs_and_dashes : Bool :=
  let more := [0x0953, 0x1CE2, 0x1CED]
  let of (rules : List Rule) (text : List Nat) := becomes "Deva" "dev2" (devanagari ++ more) 2 rules text
  of [] [0x0915, 0x093F, 0x094D] = some [4, 1, 3] &&
  of [] [0x0915, 0x0953] = some [1, 11] && of [] [0x0915, 0x1CE2] = some [1, 12] && of [] [0x0915, 0x1CED] = some [1, 13] &&
  of [⟨"half", [1, 3], [14]⟩] [0x0915, 0x094D, 0x2D] = some [1, 3, 9] && of [] [0x2D, 0x093F] = some [4, 9] &&
  -- alone it has a circle
  of [] [0x20, 0x093F] = some [10, 4, 8]

/-- spec 064 FR6: the sign E of Gujarati goes with its neighbors, before a letter after the base (`script-gujarati#character-reordering-classes-for-gujarati`,
`docs/spec-issues/opentype-gujarati-vowel-sign-e.md`). -/
def the_sign_that_lost_a_digit : Bool :=
  let row := Scripts.Gujarati.reordered.find? fun r => r.characters.has 0x0AC7
  row.any fun r => r.place = .AfterSubscript && r.characters.has 0x0AC5 && r.characters.has 0x0AC8

#guard a_reph_behind_signs
#guard half_forms
#guard signs_and_dashes
#guard the_sign_that_lost_a_digit

/-! ## Other scripts -/

/-- spec 064 FR6: jamo that form a syllable of today are one character, without any feature, and those of an old syllable have the feature of
their kind (`script-hangul#analyze-the-syllables`). A font without the character keeps the jamo as they are. -/
def syllables_of_hangul : Bool :=
  let jamo := [0x1112, 0x1161, 0x11AB, 0x119E]
  let forms : List Rule := [⟨"ljmo", [1], [6]⟩, ⟨"vjmo", [2], [7]⟩, ⟨"tjmo", [3], [8]⟩, ⟨"vjmo", [4], [9]⟩]
  let of (characters : List Nat) (text : List Nat) := becomes "Hang" "hang" characters 5 forms text
  of (jamo ++ [0xD55C]) [0x1112, 0x1161, 0x11AB] = some [5] && of (jamo ++ [0x20]) [0x1112, 0x1161, 0x11AB] = some [1, 2, 3] &&
  of (jamo ++ [0x20]) [0x1112, 0x119E, 0x11AB] = some [6, 9, 8]

/-- spec 064 FR6: an Alaph in the middle of a word has `med2` behind a letter that joins it only, and at the end `fin3` behind a Dalath and
`fin2` behind a Waw (`features_ko#tag-med2/8`, `features_fj#tag-fin2/8`, `features_fj#tag-fin3/8`). -/
def forms_of_alaph : Bool :=
  let rules : List Rule := ["med2", "fin2", "fin3", "fina", "isol"].zipIdx.map fun (tag, k) => ⟨tag, [1], [6 + k]⟩
  let of (text : List Nat) := becomes "Syrc" "syrc" [0x0710, 0x0712, 0x0715, 0x0718, 0x20] 5 rules text { direction := .leftToRight }
  of [0x0712, 0x0710, 0x0712] = some [2, 6, 2] && of [0x0715, 0x0710, 0x0712] = some [3, 10, 2] &&
  of [0x0715, 0x0710] = some [3, 8] && of [0x0718, 0x0710] = some [4, 7] && of [0x0712, 0x0710] = some [2, 9]

/-- spec 064 FR6: a mark on a space needs `U+200D` between them to stand alone in Arabic and Thai, and else it has a circle
(`script-arabic#handling-invalid-combining-marks/3`, `script-thai#invalid-combining-marks/3`). In Khmer a space is enough
(`script-khmer#invalid-combining-marks/3`). -/
def marks_on_a_space : Bool :=
  let of (script tag : String) (mark : Nat) (text : List Nat) :=
    becomes script tag [0x20, mark, 0x25CC, 0x200D] 0 [] text { direction := .leftToRight, removesInvisible := true }
  of "Arab" "arab" 0x064E [0x20, 0x064E] = some [1, 3, 2] && of "Arab" "arab" 0x064E [0x20, 0x200D, 0x064E] = some [1, 2] &&
  of "Thai" "thai" 0x0E34 [0x20, 0x0E34] = some [1, 3, 2] && of "Thai" "thai" 0x0E34 [0x20, 0x200D, 0x0E34] = some [1, 2] &&
  of "Khmr" "khmr" 0x17B7 [0x20, 0x17B7] = some [1, 2]

#guard syllables_of_hangul
#guard forms_of_alaph
#guard marks_on_a_space

/-- spec 064 FR6: a sign without a base stands on a dotted circle, and in a font without one on the glyph for missing characters
(`script-devanagari#invalid-combining-marks/7`, `script-use#handling-invalid-combining-marks/4`, `script-thai#invalid-combining-marks/8`). -/
def signs_without_a_circle : Bool :=
  let of (script tag : String) (letter sign : Nat) := becomes script tag [letter, sign] 0 [] [sign] { direction := .leftToRight } = some [0, 2] &&
    becomes script tag [letter, sign, 0x25CC] 0 [] [sign] { direction := .leftToRight } = some [3, 2]
  of "Beng" "bng2" 0x0995 0x09C1 && of "Deva" "dev2" 0x0915 0x0941 && of "Gujr" "gjr2" 0x0A95 0x0AC1 && of "Guru" "gur2" 0x0A15 0x0A41 &&
  of "Knda" "knd2" 0x0C95 0x0CC1 && of "Mlym" "mlm2" 0x0D15 0x0D41 && of "Orya" "ory2" 0x0B15 0x0B41 && of "Taml" "tml2" 0x0B95 0x0BC1 &&
  of "Telu" "tel2" 0x0C15 0x0C41 && of "Mymr" "mym2" 0x1000 0x102F && of "Khmr" "khmr" 0x1780 0x17BB && of "Thai" "thai" 0x0E01 0x0E38 &&
  of "Laoo" "lao " 0x0E81 0x0EB8 && of "Arab" "arab" 0x0628 0x064E && of "Syrc" "syrc" 0x0712 0x0730 && of "Hebr" "hebr" 0x05D0 0x05B4 &&
  of "Thaa" "thaa" 0x0780 0x07A6 &&
  -- the Universal engine
  of "Bugi" "bugi" 0x1A00 0x1A18 && of "Java" "java" 0xA984 0xA9B8 && of "Sinh" "sinh" 0x0D9A 0x0DD4 && of "Tibt" "tibt" 0x0F40 0x0F74 && of "Bali" "bali" 0x1B13 0x1B38

#guard signs_without_a_circle

/-- spec 064 FR6: a syllable of Khmer has one vowel sign, and a second one begins a cluster on a circle (`script-khmer#invalid-combining-marks`,
`script-khmer#canonical-ordering/1`). `U+200C` before a register shifter keeps it above the base, as the third example of
`script-khmer#regshift-case` has it. Behind a Ro that goes to the left a vowel below has `cfar` (`features_ae#tag-cfar/14`). -/
def syllables_of_khmer : Bool :=
  let own := [0x1780, 0x17C1, 0x17B6, 0x17BB, 0x17B7, 0x25CC, 0x17CA, 0x200C, 0x17D2, 0x179A]
  let of (rules : List Rule) (text : List Nat) := becomes "Khmr" "khmr" own 3 rules text { removesInvisible := true }
  of [] [0x1780, 0x17C1, 0x17B6] = some [2, 1, 6, 3] && of [] [0x1780, 0x17BB, 0x17B7] = some [1, 4, 6, 5] &&
  of [] [0x1780, 0x17C1] = some [2, 1] &&
  of [⟨"blwf", [7], [11]⟩] [0x1780, 0x17CA, 0x17B7] = some [1, 11, 5] && of [⟨"blwf", [7], [11]⟩] [0x1780, 0x200C, 0x17CA, 0x17B7] = some [1, 7, 5] &&
  of [⟨"blwf", [7], [11]⟩] [0x1780, 0x17CA, 0x200C, 0x17B7] = some [1, 7, 5] &&
  of [⟨"pref", [9, 10], [12]⟩, ⟨"cfar", [4], [13]⟩] [0x1780, 0x17D2, 0x179A, 0x17BB] = some [12, 1, 13] &&
  of [⟨"cfar", [4], [13]⟩] [0x1780, 0x17BB] = some [1, 4]

#guard syllables_of_khmer

/-- Glyphs with the places where they are. -/
def placed (data : ByteArray) (o : TextOptions) (text : List Nat) : Option (List (Nat × Rat)) :=
  (do (← Font.ofFile data).layout #[] text o : Read (List PlacedGlyph)).toOption.map fun line => line.map fun g => (g.glyph, g.x)

/-- spec 064 FR6: a client can ask for the model of the script's own page, and else the Universal engine shapes these four (`Script.modelOf`). A
repaya of Sinhala goes behind the whole base with its yansaya (`script-sinhala#reordering-characters`), and the example of Buginese with U+034F
is one cluster, whose vowels go to its start (`script-buginese#reordering-pre-base-vowels-vpre`). -/
def models_of_the_pages : Bool :=
  let sinhala := [0x0DBB, 0x0DCA, 0x200D, 0x0D9A, 0x0DBA, 0x0DD9, 0x0DDA]
  let old (script tag : String) (own : List Nat) (rules : List Rule) (text : List Nat) := becomes script tag own 3 rules text { isOlder := true, removesInvisible := true }
  -- Ra, virama, U+200D: the repaya, glyph 8. A virama, U+200D and Ya: the yansaya, glyph 9
  let rules : List Rule := [⟨"rphf", [1, 2, 3], [8]⟩, ⟨"vatu", [2, 3, 5], [9]⟩]
  old "Sinh" "sinh" sinhala rules [0x0DBB, 0x0DCA, 0x200D, 0x0D9A] = some [4, 8] &&
  old "Sinh" "sinh" sinhala rules [0x0DBB, 0x0DCA, 0x200D, 0x0D9A, 0x0DCA, 0x200D, 0x0DBA] = some [4, 9, 8] &&
  -- behind a conjunct it stands behind all of its letters
  old "Sinh" "sinh" sinhala rules [0x0DBB, 0x0DCA, 0x200D, 0x0D9A, 0x0DCA, 0x200D, 0x0DBB] = some [4, 2, 1, 8] &&
  -- a sign in two parts has the first one before the base
  old "Sinh" "sinh" sinhala rules [0x0D9A, 0x0DDA] = some [6, 4, 7] &&
  (let own := [0x1A00, 0x1A19, 0x1A17, 0x034F, 0x25CC]
   old "Bugi" "bugi" own [] [0x1A00, 0x1A19, 0x034F, 0x1A19, 0x034F, 0x1A17] = some [2, 2, 1, 3]) &&
  Script.modelOf "Sinh" = .universal && Script.modelOf "Sinh" true = .sinhala && Script.modelOf "Bugi" = .universal && Script.modelOf "Bugi" true = .buginese &&
  Script.modelOf "Java" = .universal && Script.modelOf "Java" true = .javanese && Script.modelOf "Tibt" = .universal && Script.modelOf "Tibt" true = .tibetan

/-- spec 064 FR6: the mark of an abbreviation in five parts over a word of three letters (`script-syriac#stretching-glyph-decomposition`): the
first, the third and the last at even distances from its start to its end, and the second and the fourth as often as they fill what is between
them. The parts are marks, 10 wide those that stay and 5 the others, and the word has 60 units: 15 are between two parts. From right to left the
parts are the same from the other side. -/
def an_abbreviation_is_stretched : Bool :=
  let own := [0x070F, 0x0712, 0x0718]
  -- the parts are marks by the font's own classes
  let data := fontWith "syrc" own 2 [⟨"stch", [1], [4, 5, 4, 5, 4]⟩] (fun k => if k = 4 then 10 else if k = 5 then 5 else 20) (marks := (4, 5))
  let of (direction : Layout.Direction) := placed data { script := "Syrc", direction } [0x070F, 0x0712, 0x0718, 0x0712]
  of .leftToRight = some ([(4, 0), (5, 10), (5, 15), (5, 20), (4, 25), (5, 35), (5, 40), (5, 45)] ++ [(2, 0), (3, 20), (2, 40)] ++ [(4, 50)]) &&
  of .rightToLeft = some ([(4, 0)] ++ [(2, 0), (3, 20), (2, 40)] ++ [(5, 10), (5, 15), (5, 20), (4, 25), (5, 35), (5, 40), (5, 45), (4, 50)])

/-- spec 064 FR6: `ccmp` sees the run of text in scripts whose pages have it so (`script-lao#features`), and one syllable at a time in those that
have that (`script-devanagari#presentation-forms`). -/
def composition_in_a_run : Bool :=
  let of (script tag : String) (letter : Nat) := becomes script tag [letter] 1 [⟨"ccmp", [1, 1], [2]⟩] [letter, letter] { direction := .leftToRight }
  of "Latn" "latn" 0x61 = some [2] && of "Laoo" "lao " 0x0E99 = some [2] && of "Arab" "arab" 0x0628 = some [2] && of "Deva" "dev2" 0x0915 = some [1, 1]

#guard models_of_the_pages
#guard an_abbreviation_is_stretched
#guard composition_in_a_run

end Fonts.Script.Test
