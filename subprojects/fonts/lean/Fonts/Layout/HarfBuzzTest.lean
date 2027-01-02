import Fonts.Layout.Described
import Fonts.Layout.HarfBuzz
import Fonts.Script.Test

/-!
# The profile of HarfBuzz, choice by choice

Each case has two texts or two answers: what the pages say, and what HarfBuzz 15.2.0 gave when it was asked with the same font. They are the choices that no test of HarfBuzz's own suite notices, so that each one is held by a test
(spec 004 FR6). `docs/disagreements.md` has them in words.
-/

namespace Fonts.Layout.HarfBuzzTest

open Fonts.FileTest Fonts.Script.Test

/-- A text with the rules of the pages, and with HarfBuzz's. -/
def both (script tag : String) (characters : List Nat) (more : Nat) (rules : List Script.Test.Rule) (text : List Nat) (o : TextOptions := {}) : Option (List Nat) × Option (List Nat) :=
  (becomes script tag characters more rules text o, becomes script tag characters more rules text { o with profile := .harfBuzz })

/-- The same with the places of the glyphs, for a font of any making. -/
def places (font : ByteArray) (o : TextOptions) (text : List Nat) : Option (List (Nat × Rat)) × Option (List (Nat × Rat)) :=
  (placed font o text, placed font { o with profile := .harfBuzz } text)

/-! ## Features -/

/-- `mirrorOf?`: U+2220 has a mirror image since Unicode 11, which OpenType's list of Unicode 5.1 doesn't have (`ompl#`). -/
def mirrored_by_unicode : Bool :=
  both "Hebr" "hebr" [0x2220, 0x29A3, 0x5D0] 0 [] [0x5D0, 0x2220] { direction := .rightToLeft } = (some [1, 3], some [2, 3])

/-- `usersDecide`: a form that a user asks for is on for every letter, whatever its place in the word (`features_fj#tag-init/18`). -/
def a_form_for_every_letter : Bool :=
  both "Arab" "arab" [0x628] 1 [⟨"init", [1], [2]⟩] [0x628, 0x628] { direction := .leftToRight, features := [("init", 1)] } = (some [2, 1], some [2, 2]) &&
  both "Arab" "arab" [0x628] 1 [⟨"init", [1], [2]⟩] [0x628, 0x628] { direction := .leftToRight, features := [("init", 0)] } = (some [2, 1], some [1, 1])

/-- `fixed`: nobody can turn on `liga` in Indic scripts, nor turn off `clig` in Khmer. -/
def what_a_user_cannot_change : Bool :=
  (both "Deva" "dev2" [0x0915] 1 [⟨"liga", [1, 1], [2]⟩] [0x0915, 0x0915] { features := [("liga", 1)] }).2 = some [1, 1] &&
  (both "Khmr" "khmr" [0x1780] 1 [⟨"clig", [1, 1], [2]⟩] [0x1780, 0x1780] { features := [("clig", 0)] }).2 = some [2] &&
  (both "Latn" "latn" [0x61] 1 [⟨"clig", [1, 1], [2]⟩] [0x61, 0x61] { features := [("clig", 0)] }).2 = some [1, 1]

/-- `olderTags`: a font whose rules for Odia are under `orya` is shaped with them, though "the script tag “orya” is never used" (`script-oriya#appendix-a-writing-system-tags`). -/
def an_old_tag_of_odia : Bool :=
  both "Orya" "orya" [0x0B15, 0x0B30, 0x0B4D] 1 [⟨"rphf", [2, 3], [4]⟩] [0x0B30, 0x0B4D, 0x0B15] = (some [2, 3, 1], some [1, 4])

/-- `looksUpEverywhere`: `vert` is taken from another script of the font when that of the text has none. -/
def upright_forms_of_another_script : Bool :=
  both "Latn" "grek" [0x61] 1 [⟨"vert", [1], [2]⟩] [0x61] { direction := .topToBottom, turnsGlyphs := false } = (some [1], some [2]) &&
  (both "Latn" "grek" [0x61] 1 [⟨"liga", [1], [2]⟩] [0x61]).2 = some [1]

/-- `firstWithAllTypes`: `rvrn` can put several glyphs in the place of one (`features_pt#tag-rvrn`), and a user can turn it off. -/
def first_of_all_with_every_type : Bool :=
  both "Latn" "latn" [0x61] 2 [⟨"rvrn", [1], [2, 3]⟩] [0x61] = (some [1], some [2, 3]) &&
  both "Latn" "latn" [0x61] 1 [⟨"rvrn", [1], [2]⟩] [0x61] { features := [("rvrn", 0)] } = (some [2], some [1])

/-- `hasCharactersFirst`: `cv01` comes with all others, behind the forms of a script (`features_ae#tag-cv01--cv99/62`). -/
def characters_with_all_others : Bool :=
  both "Arab" "arab" [0x628, 0x62A] 2 [⟨"init", [3], [4]⟩, ⟨"cv01", [1], [3]⟩] [0x628, 0x62A] { direction := .leftToRight, features := [("cv01", 1)] } = (some [4, 2], some [3, 2])

/-- `withoutThose` as it is meant: one glyph that goes after the other, whose number its neighbors take. -/
def withoutEach (isMonotone : Bool) (line : List (Bool × Nat × Nat)) : List (Bool × Nat × Nat) := go line.length line []
where
  number (x : Bool × Nat × Nat) : Nat := x.2.1
  renumbered (old new : Nat) (l : List (Bool × Nat × Nat)) : List (Bool × Nat × Nat) := (l.takeWhile (number · = old)).map (fun (gone, _, name) => (gone, new, name)) ++ l.dropWhile (number · = old)
  go : Nat → List (Bool × Nat × Nat) → List (Bool × Nat × Nat) → List (Bool × Nat × Nat)
    | 0, _, done => done.reverse
    | _, [], done => done.reverse
    | left + 1, x :: rest, done =>
      if !x.1 then go left rest (x :: done)
      else match done, rest with
        | y :: _, _ => go left rest (if number x < number y && !rest.head?.any (number · = number x) then renumbered (number y) (number x) done else done)
        | [], z :: _ => go left (if isMonotone then renumbered (number z) (min (number z) (number x)) rest else rest) done
        | [], [] => []

/-- spec 064 FR6: glyphs that go are taken out in one pass, and what is left is the same as when they go one after the other: every line of up to five glyphs, of which any can go, with any of three numbers. -/
def glyphs_that_go : Bool :=
  let rec lines : Nat → List (List (Bool × Nat × Nat))
    | 0 => [[]]
    | n + 1 => (lines n).flatMap fun l => [false, true].flatMap fun gone => [0, 1, 2].map fun number => (gone, number, n) :: l
  [true, false].all fun isMonotone => (List.range 6).all fun n => (lines n).all fun l => Shaping.withoutThose (·.1) (·.2.1) (fun (gone, _, name) number => (gone, number, name)) isMonotone l == withoutEach isMonotone l

#guard glyphs_that_go
/-- spec 064 FR6: `hasFractions`: where somebody asks for `frac`, the digits around a slash have `numr` and `dnom` by themselves (`features_ae#tag-dnom/8`, `features_ko#tag-numr/9`), and `numr` the slash too. HarfBuzz does nothing at `U+002F`, and the
same at `U+2044` whether `frac` is asked for or not. -/
def parts_of_a_fraction : Bool :=
  let rules : List Script.Test.Rule := [⟨"numr", [1], [5]⟩, ⟨"numr", [2], [7]⟩, ⟨"dnom", [3], [6]⟩]
  let of (slash : Nat) (o : TextOptions) := both "Latn" "latn" [0x31, 0x2F, 0x32, 0x2044] 3 rules [0x31, slash, 0x32] o
  of 0x2F { features := [("frac", 1)] } = (some [5, 7, 6], some [1, 2, 3]) && of 0x2F {} = (some [1, 2, 3], some [1, 2, 3]) &&
  of 0x2044 { features := [("frac", 1)] } = (some [5, 4, 6], some [5, 4, 6]) && of 0x2044 {} = (some [1, 4, 3], some [5, 4, 6]) &&
  -- what somebody says of a part counts, and a part of the text alone has it
  of 0x2F { features := [("frac", 1), ("numr", 0)] } = (some [1, 2, 6], some [1, 2, 3]) && of 0x2F { parts := [(0, 2, "frac", 1)] } = (some [5, 7, 3], some [1, 2, 3]) &&
  -- a font without `frac` needs `numr` and `dnom` both, and one that somebody has off is none
  (both "Latn" "latn" [0x31, 0x2F, 0x32, 0x2044] 3 [⟨"dnom", [3], [6]⟩] [0x31, 0x2044, 0x32]).2 = some [1, 4, 3] && (of 0x2044 { features := [("numr", 0)] }).2 = some [1, 4, 3] &&
  (of 0x2044 { features := [("numr", 0)], parts := [(0, 1, "numr", 1)] }).2 = some [5, 4, 6] && (both "Latn" "latn" [0x31, 0x2F, 0x32, 0x2044] 3 (⟨"frac", [4], [7]⟩ :: rules) [0x31, 0x2044, 0x32] { features := [("numr", 0)] }).2 = some [1, 7, 6] &&
  -- digits between two slashes are of both fractions: glyph 1 is 5 in front of a slash, and the last rule of the font has the last word
  (both "Latn" "latn" [0x31, 0x2F, 0x32, 0x2044] 3 rules [0x32, 0x2044, 0x31, 0x2044, 0x32]).2 = some [3, 4, 5, 4, 6] &&
  -- what somebody asks for the whole text has its first bit on here: a value of 2 is 3, the third form of the glyph, and one of 4 is the fifth, which this glyph has not
  (let forms := words [3, 0, 1, 8] ++ words [1, 8, 1, 14] ++ covers 1 ++ words [3, 5, 6, 7]
   let font := fontFile 0x00010000 [("GSUB", layoutTable "latn" [("frac", forms)]), ("cmap", cmap [0x31, 0x2044, 0x32]), ("head", headTable 1000 100), ("hhea", metricsHeader 8), ("hmtx", words (List.replicate 16 0)), ("maxp", words [0, 0x5000, 8])]
   let of (value : Nat) : Option (List Nat) := shaped font { features := [("frac", value)], profile := .harfBuzz } [0x31, 0x2044, 0x32]
   of 1 = some [5, 2, 3] && of 2 = some [7, 2, 3] && of 3 = some [7, 2, 3] && of 4 = some [1, 2, 3])

#guard parts_of_a_fraction
#guard mirrored_by_unicode
#guard a_form_for_every_letter
#guard what_a_user_cannot_change
#guard an_old_tag_of_odia
#guard upright_forms_of_another_script
#guard first_of_all_with_every_type
#guard characters_with_all_others

/-! ## The line -/

/-- `circlePeriod?`: a sign without a letter needs a dotted circle, and gets none when it is the fifteenth cluster behind the last one that got one, or the thirtieth: here behind a sign, some letters and a danda. -/
def circles_that_are_forgotten : Bool :=
  let circles (letters : Nat) : Nat × Nat :=
    let of (line : Option (List Nat)) : Nat := (line.getD []).count 3
    let r := both "Deva" "dev2" [0x0915, 0x0902, 0x25CC, 0x0964] 0 [] (0x0902 :: List.replicate letters 0x0915 ++ [0x0964, 0x0902])
    (of r.1, of r.2)
  [0, 12, 14, 27, 29].all (circles · = (2, 2)) && [13, 28].all (circles · = (2, 1))

/-- `marksLoseWidthsLate`: a mark that `GPOS` makes wider still has no width in the end; by the page about features it would keep what was added. -/
def widths_of_marks_last : Bool :=
  let font := fontWith "latn" [0x61, 0x0301, 0x62] 0 [] (marks := (2, 2)) (positions := [("dist", wider 2 7)])
  places font { features := [("dist", 1)] } [0x61, 0x0301, 0x62] = (some [(1, 0), (2, 10), (3, 17)], some [(1, 0), (2, 10), (3, 10)])

/-- `needsOwnTag`: a font that has only `DFLT` or `latn` is shaped with the standard model, without the forms of the script's own. -/
def a_font_without_the_script : Bool :=
  both "Deva" "latn" [0x0915, 0x093F] 0 [] [0x0915, 0x093F] = (some [2, 1], some [1, 2]) && both "Deva" "dev2" [0x0915, 0x093F] 0 [] [0x0915, 0x093F] = (some [2, 1], some [2, 1])

/-- `mostAround`: of the characters around a text five count for the forms of its letters. -/
def five_characters_around : Bool :=
  let of (marks : Nat) := both "Arab" "arab" [0x628] 1 [⟨"fina", [1], [2]⟩] [0x628] { direction := .leftToRight, before := 0x628 :: List.replicate marks 0x064B }
  of 4 = (some [2], some [2]) && of 5 = (some [2], some [1])

/-- `whole`: U+0931 is asked for as it is, also when the font has only its parts. -/
def letters_that_stay_whole : Bool :=
  (both "Deva" "dev2" [0x0930, 0x093C] 0 [] [0x0931]).2 = some [0] && (both "Deva" "dev2" [0x0930, 0x093C, 0x0931] 0 [] [0x0931]).2 = some [3]

/-- `hasCircleAtStart`: a mark at the beginning of a paragraph stands on a dotted circle in every script. -/
def a_mark_at_the_beginning : Bool :=
  let of (o : TextOptions) := both "Latn" "latn" [0x0301, 0x25CC, 0x61] 0 [] [0x0301] o
  of { isAtStart := true } = (some [1], some [2, 1]) && of {} = (some [1], some [1]) && of { isAtStart := true, before := [0x61] } = (some [1], some [1])

/-- `deletes`: a sequence of no glyphs takes its glyph away, which the page forbids to a font (`gsub#lookup-type-2-subtable-multiple-substitution`). -/
def a_glyph_that_goes_away : Bool :=
  both "Latn" "latn" [0x61, 0x62] 0 [⟨"ccmp", [1], []⟩] [0x61, 0x62] = (some [1, 2], some [2])

#guard circles_that_are_forgotten
#guard widths_of_marks_last
#guard a_font_without_the_script
#guard five_characters_around
#guard letters_that_stay_whole
#guard a_mark_at_the_beginning
#guard a_glyph_that_goes_away

/-- The lines of glyphs with their heights: where each one is and how far the pen goes on. -/
def heights (data : ByteArray) (o : TextOptions) (text : List Nat) : Option (List (Nat × Rat × Rat)) :=
  (do (← Font.ofFile data).layout #[] text o : Read (List PlacedGlyph)).toOption.map fun line => line.map fun g => (g.glyph, g.y, g.advance)

/-- spec 064 FR6: a pair of `kern` for vertical lines is an upper glyph and the one below it, and a value above 0 moves them apart (`kern#format-0`). `KernManner.isUpwards`: in HarfBuzz it moves them together, half of it on each of the
two. -/
def kerning_of_a_vertical_line : Bool :=
  -- one subtable without the bit for horizontal text: 100 between glyph 1 and glyph 2
  let kern := FileTest.words [0, 1, 0, 20, 0, 1, 6, 0, 0, 1, 2, 100]
  let count := 3
  let font := FileTest.fontFile 0x00010000 [
    ("cmap", Script.Test.cmap [0x61, 0x62]), ("head", FileTest.headTable 1000 100), ("hhea", FileTest.metricsHeader count), ("hmtx", FileTest.words [0, 0, 100, 0, 100, 0]), ("kern", kern),
    ("maxp", FileTest.words [0, 0x5000, count])]
  let of (profile : Profile) (text : List Nat) := (heights font { profile, direction := .topToBottom, features := [("vkrn", 1)] } text).map (·.map (·.2.2))
  let last (profile : Profile) (text : List Nat) : Option Rat := do
    let line ← heights font { profile, direction := .topToBottom, features := [("vkrn", 1)] } text
    return (← line[0]?).2.1 - (← line[1]?).2.1
  -- each glyph is as high as the line of `hhea`, 1000
  of {} [0x61, 0x62] = some [1100, 1000] && of {} [0x62, 0x61] = some [1000, 1000] && of .harfBuzz [0x61, 0x62] = some [950, 950] && of .harfBuzz [0x62, 0x61] = some [1000, 1000] &&
  last {} [0x61, 0x62] = some 1100 && last .harfBuzz [0x61, 0x62] = some 900

#guard kerning_of_a_vertical_line

/-- spec 064 FR6: `hasPresentationForms`: letters of a font without `GSUB` get Unicode's characters for their forms, two marks and some letters become one (`presentationLigatures`), and Lam, Lam and Heh are `U+F201` (`ownLigatures`). By the
page the forms are in `GSUB` alone (`script-arabic#features`). -/
def forms_without_rules : Bool :=
  -- each character is a glyph, by its place in the list
  let own := [0x0628, 0x0644, 0x0627, 0x0647, 0x064E, 0x0651, 0x200C, 0xF201, 0xFC60, 0xFE8D, 0xFE8E, 0xFE8F, 0xFE90, 0xFE91, 0xFE92, 0xFEDF, 0xFEE0, 0xFEEA, 0xFEFB, 0xFEFC]
  let count := own.length + 1
  let font := FileTest.fontFile 0x00010000 [
    ("cmap", Script.Test.cmap own), ("head", FileTest.headTable 1000 100), ("hhea", FileTest.metricsHeader count), ("hmtx", FileTest.words ((List.range count).flatMap fun _ => [600, 0])),
    ("maxp", FileTest.words [0, 0x5000, count])]
  let of (profile : Profile) (text : List Nat) : Option (List Nat) := shaped font { profile, script := "Arab", direction := .rightToLeft } text
  let place (chars : List Nat) : Option (List Nat) := (chars.reverse.mapM fun c => own.findIdx? (· = c)).map (·.map (· + 1))
  of {} [0x0628, 0x0628, 0x0628] = place [0x0628, 0x0628, 0x0628] && of .harfBuzz [0x0628, 0x0628, 0x0628] = place [0xFE91, 0xFE92, 0xFE90] && of .harfBuzz [0x0628] = place [0xFE8F] &&
  of .harfBuzz [0x0628, 0x0644, 0x0627] = place [0xFE91, 0xFEFC] && of .harfBuzz [0x0644, 0x0627] = place [0xFEFB] && of .harfBuzz [0x0644, 0x0644, 0x0647] = place [0xF201] &&
  of .harfBuzz [0x0628, 0x064E, 0x0651] = place [0xFE8F, 0xFC60] && of .harfBuzz [0x0644, 0x064E, 0x0627] = place [0xFEFB, 0x064E]

#guard forms_without_rules

/-! ## The Indic scripts

What HarfBuzz gave for each text in these five fonts, in the order of the line: each glyph by its place in the list, and the ones that rules make behind it. -/

/-- A text in a font of an Indic script with HarfBuzz's profile, spaces for joiners left out of the line. -/
def indic (script tag : String) (characters : List Nat) (more : Nat) (rules : List Script.Test.Rule) (text : List Nat) : Option (List Nat) :=
  becomes script tag characters more rules text { profile := .harfBuzz, removesInvisible := true }

/-- spec 064 FR6: Devanagari: a joiner between a letter and its sign ends the syllable; no reph on a space; the reph stops at a virama that is seen, and goes before signs behind the base; a nukta and a virama. -/
def choices_for_devanagari : Bool :=
  let own := [0x0915, 0x0930, 0x094D, 0x093F, 0x093E, 0x200D, 0x25CC, 0x093C, 0x092F, 0x20]
  let of := indic "Deva" "dev2" own 3 [⟨"rphf", [2, 3], [11]⟩, ⟨"half", [1, 3], [12]⟩, ⟨"blwf", [3, 2], [13]⟩]
  of [0x0915, 0x094D, 0x200D, 0x093F] = some [12, 4, 7] && of [0x0930, 0x094D, 0x20, 0x093F] = some [2, 3, 10, 4, 7] &&
  of [0x0930, 0x094D, 0x0915, 0x093E] = some [1, 5, 11] && of [0x0930, 0x094D, 0x092F, 0x094D, 0x0915] = some [9, 3, 11, 1] &&
  of [0x0915, 0x093C, 0x094D, 0x0915] = some [1, 8, 3, 1] && of [0x0930, 0x094D, 0x200D, 0x0915] = some [2, 3, 1] && of [0x0915, 0x094D, 0x0930, 0x094D, 0x092F] = some [1, 13, 3, 9]

/-- Kannada, Gurmukhi and Malayalam: a joiner before a virama; the reph of Gurmukhi behind a sign below; and a Ra before the base that ends the search for it only when it stands last. -/
def choices_for_other_scripts : Bool :=
  let kannada := indic "Knda" "knd2" [0x0C95, 0x0CB0, 0x0CCD, 0x0CC6, 0x200D] 3 [⟨"rphf", [2, 3], [6]⟩, ⟨"blwf", [3, 1], [7]⟩, ⟨"blwf", [3, 2], [8]⟩]
  let gurmukhi := indic "Guru" "gur2" [0x0A15, 0x0A30, 0x0A4D, 0x0A47, 0x0A02, 0x0A42] 2 [⟨"rphf", [2, 3], [7]⟩, ⟨"blwf", [3, 2], [8]⟩]
  let malayalam := indic "Mlym" "mlm2" [0x0D15, 0x0D30, 0x0D4D, 0x0D32, 0x0D4E] 2 [⟨"pref", [3, 2], [6]⟩, ⟨"blwf", [3, 4], [7]⟩]
  kannada [0x0CB0, 0x200D, 0x0CCD, 0x0C95] = some [2, 7] && kannada [0x0C95, 0x0CCD, 0x0C95, 0x0CCD] = some [1, 7, 3] && kannada [0x0CB0, 0x0CCD, 0x0C95] = some [1, 6] &&
  kannada [0x0C95, 0x0CCD, 0x0CB0, 0x0CC6] = some [1, 4, 8] &&
  gurmukhi [0x0A30, 0x0A4D, 0x0A15, 0x0A42] = some [1, 6, 7] && gurmukhi [0x0A15, 0x0A02, 0x0A47] = some [1, 5, 4] &&
  malayalam [0x0D15, 0x0D4D, 0x0D32, 0x0D4D, 0x0D30] = some [6, 1, 7] && malayalam [0x0D15, 0x0D4D, 0x0D30, 0x0D4D, 0x0D32] = some [1, 3, 2, 7] && malayalam [0x0D4E, 0x0D15] = some [1, 5]

/-- Telugu: a reph only where `U+200D` stands behind the virama. -/
def a_reph_that_is_asked_for : Bool :=
  let of := indic "Telu" "tel2" [0x0C15, 0x0C30, 0x0C4D, 0x0C62, 0x200D] 2 [⟨"rphf", [2, 3, 5], [6]⟩, ⟨"blwf", [3, 1], [7]⟩]
  of [0x0C30, 0x0C4D, 0x0C15] = some [2, 7] && of [0x0C30, 0x0C4D, 0x200D, 0x0C15] = some [1, 6] && of [0x0C15, 0x0C4D, 0x0C15, 0x0C62] = some [1, 4, 7]

#guard choices_for_devanagari
#guard choices_for_other_scripts
#guard a_reph_that_is_asked_for

/-! ## What a font says of its features -/

/-- spec 064 FR6: a set and a variant of characters say how they are called, and a size for what it is made (`chapter2#feature-table/12`): numbers of names, and the characters that a variant is about. -/
def features_that_describe_themselves : Bool :=
  let read (tag : String) (bytes : List Int) : Option Described := (Described.read tag (FileTest.window (FileTest.words bytes))).toOption.join
  read "ss03" [0, 256] = some (.set 256) && read "ss03" [1, 256] = none && read "liga" [0, 256] = none &&
  read "size" [100, 2, 300, 80, 120] = some (.size { design := 100, range? := some (80, 120), subfamily := 2, name := 300 }) && read "size" [100, 0, 300, 80, 120] = some (.size { design := 100 }) &&
  -- a variant with two forms, about U+10041 and `a`
  read "cv01" [0, 256, 257, 258, 2, 259, 2, 0x0100, 0x4100, 0x0061] = some (.character 256 257 258 [259, 260] [0x10041, 0x61]) &&
  read "cv01" [0, 256, 0, 0, 0, 259, 0] = some (.character 256 0 0 [] []) &&
  scriptName? (.of "latn") = some "Latin" && scriptName? (.of "xxxx") = none

#guard features_that_describe_themselves

/-- spec 064 FR6: a font says where the baselines of a script are and how far its glyphs reach (`base#baseline-data`, `base#minmax-extents`), and where a caret can stand inside of a ligature (`gdef#ligature-caret-list-table`). -/
def lines_and_carets : Bool :=
  let tag (t : String) : List UInt8 := FileTest.long (Tag.of t).code
  -- `BASE` with the baselines `ideo` and `romn` for Latin, the second one its default, and glyphs from -300 to 900
  let axis := FileTest.words [2] ++ tag "ideo" ++ tag "romn"
  let values := FileTest.words [1, 2, 8, 12, 1, -170, 1, 0]
  let extent := FileTest.words [6, 10, 0, 1, -300, 1, 900]
  let script := FileTest.words [6, 6 + values.length, 0] ++ values ++ extent
  let list := FileTest.words [1] ++ tag "latn" ++ FileTest.words [8] ++ script
  let whole := FileTest.words [1, 0, 8, 0] ++ FileTest.words [4, 4 + axis.length] ++ axis ++ list
  -- `GDEF` with two carets for glyph 1, at 250 and 500
  let carets := FileTest.words [6, 1, 12] ++ covers 1 ++ FileTest.words [2, 6, 10, 1, 250, 1, 500]
  let gdef := FileTest.words [1, 0, 0, 0, 12, 0] ++ carets
  let font := FileTest.fontFile 0x00010000 [("BASE", whole), ("GDEF", gdef), ("head", FileTest.headTable 1000 100)]
  let read {α : Type} (own : Font → Read α) : Option α := (do own (← Font.ofFile font)).toOption
  let lines := read fun f => f.linesOf #[] false [.of "latn"] [] []
  (lines.map (·.baselines.default?)) = some (some (.of "romn")) && (lines.map (·.baselines.places)) = some [(.of "ideo", -170), (.of "romn", 0)] &&
  (lines.map (·.extent)) = some { min? := some (-300), max? := some 900 } && (read fun f => f.linesOf #[] true [.of "latn"] [] []).map (·.baselines.places) = some [] &&
  (read fun f => f.caretsOf #[] false 1) = some [250, 500] && (read fun f => f.caretsOf #[] false 2) = some []

#guard lines_and_carets

/-! ## Languages -/

/-- spec 064 FR6: which language system a tag of BCP 47 asks for: by its language, its script, its region and its variants (`languagetags#`). -/
def systems_of_languages : Bool :=
  let is (tag : String) (own : List String) : Bool := languageTagsOf tag = own.map Tag.of
  is "de" ["DEU "] && is "de-AT" ["DEU "] && is "DEU " ["DEU "] && is "ja" ["JAN "] &&
  is "zh" ["ZHS "] && is "zh-TW" ["ZHT "] && is "zh-HK" ["ZHH "] && is "zh-MO" ["ZHTM", "ZHH "] && is "zh-Hant" ["ZHT "] && is "zh-Hans-HK" ["ZHS "] && is "zh-Hant-HK" ["ZHH "] && is "yue" ["ZHH "] &&
  is "el" ["ELL "] && is "el-polyton" ["PGR "] && is "ro" ["ROM "] && is "ro-MD" ["MOL ", "ROM "] && is "mo" ["MOL ", "ROM "] && is "no" ["NOR "] && is "nn" ["NYN "] &&
  is "ga" ["IRI ", "IRT "] && is "ga-Latg" ["IRT "] && is "syr-Syre" ["SYRE"] && is "en-fonipa" ["IPPH"] && is "dv" ["DIV ", "DHV "] && is "qu" ["QUZ "] && is "ckb" ["KUR "] && is "xyz" []

#guard systems_of_languages

end Fonts.Layout.HarfBuzzTest
