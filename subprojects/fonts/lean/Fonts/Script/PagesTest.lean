import Fonts.Script.Test

/-!
# What the pages of features and scripts say in single sentences

Each case is a sentence that Lean once did otherwise: a second reader found it against its page. A font is made for each, as in `Fonts.Script.Test`.
-/

namespace Fonts.Script.PagesTest

open Fonts.Script.Test Fonts.Layout

/-! ## Which features are on -/

/-- spec 064 FR6: a feature that excludes most others names those that go with it (`features_fj#tag-jp78/15`, `features_ko#tag-nalt/17`), and one can exclude those of `GSUB` alone (`features_ko#tag-ornm/19`). -/
def exceptions_of_an_exclusion : Bool :=
  let upright (tag : String) : Nat := ({ isVertical := true, isCjk := true, there := ["vert", tag], asked := [(tag, 1)] } : Occasion).value "vert"
  ["expt", "hngl", "jp78", "jp83", "jp90", "nalt", "smpl"].all (upright · = 1) &&
  !Occasion.excludes "jp78" "palt" && Occasion.excludes "nalt" "palt" && Occasion.excludes "jp78" "liga" &&
  !Occasion.excludes "ornm" "kern" && Occasion.excludes "ornm" "liga"

/-- spec 064 FR6: features that fix the widths of glyphs exclude each other (`features_ae#tag-cpct/10`, `features_pt#tag-twid/11`). -/
def one_width_at_a_time : Bool :=
  let there := ["chws", "halt", "kern", "cpct"]
  let o : Occasion := { isCjk := true, there }
  o.value "chws" = 1 && { o with asked := [("cpct", 1)] }.value "chws" = 0 &&
  { o with there := ["halt", "cpct"], asked := [("cpct", 1)] }.value "halt" = 0 && { o with there := ["halt", "cpct"] }.value "halt" = 1 &&
  ["pnum", "tnum", "fwid", "hwid", "qwid", "halt", "pwid", "palt", "kern"].all (Occasion.excludes "twid")

/-- spec 064 FR6: an italic text of Chinese, Japanese or Korean is kerned, though its glyphs would have fixed widths (`features_fj#tag-ital/11`). Kerning beside a feature for fixed widths is off, also when both
are asked for (`features_ko#tag-kern/41`). -/
def kerning_beside_widths : Bool :=
  let there := ["halt", "kern", "ital", "tnum"]
  let of (asked : List (String × Nat)) (tag : String) : Nat := ({ isCjk := true, there, asked } : Occasion).value tag
  of [] "kern" = 0 && of [("ital", 1)] "kern" = 1 && of [("ital", 1)] "halt" = 0 && of [("kern", 1), ("tnum", 1)] "kern" = 0 && of [("kern", 1)] "kern" = 1 && of [("kern", 1)] "halt" = 0

/-- spec 064 FR6: of two features that exclude each other the one for pairs counts in vertical text, too (`features_uz#tag-vchw/24`, `features_uz#tag-valt/13`). `vhal` is for a client that spaces the text itself
(`features_uz#tag-vhal/10`). -/
def spaces_in_vertical_text : Bool :=
  let of (spacesCjk : Bool) (there : List String) (tag : String) : Nat := ({ isVertical := true, isCjk := true, spacesCjk, there } : Occasion).value tag
  of false ["vchw", "valt"] "vchw" = 1 && of false ["vchw", "valt"] "valt" = 0 && of false ["valt"] "valt" = 1 &&
  of true ["vhal"] "vhal" = 1 && of false ["vhal"] "vhal" = 0

/-- spec 064 FR6: kerning for glyphs with their own widths needs the feature that gives them these (`features_ae#tag-apkn/13,17`, `features_uz#tag-vapk/12,16`). -/
def kerning_that_needs_widths : Bool :=
  let of (isVertical : Bool) (asked : List (String × Nat)) (tag : String) : Nat := ({ isVertical, there := ["palt", "vpal", "apkn", "vapk"], asked } : Occasion).value tag
  of false [("apkn", 1)] "apkn" = 0 && of false [("apkn", 1), ("palt", 1)] "apkn" = 1 && of false [("palt", 1)] "apkn" = 1 && of false [] "apkn" = 0 &&
  of true [("vapk", 1)] "vapk" = 0 && of true [("vapk", 1), ("vpal", 1)] "vapk" = 1

/-- spec 064 FR6: with 0 for the second number of `size` those after it are ignored (`features_pt#tag-size/28`). -/
def a_size_without_a_range : Bool :=
  SizeRange.of 60 0 300 139 240 = some { design := 60 } && SizeRange.of 60 0 1 0 0 = some { design := 60 } &&
  SizeRange.of 60 2 300 139 240 = some { design := 60, range? := some (139, 240), subfamily := 2, name := 300 } && SizeRange.of 0 0 0 0 0 = none &&
  (SizeRange.of 60 2 300 139 240).any fun r => !r.isFor 139 && r.isFor 140 && r.isFor 240 && !r.isFor 241

#guard exceptions_of_an_exclusion
#guard one_width_at_a_time
#guard kerning_beside_widths
#guard spaces_in_vertical_text
#guard kerning_that_needs_widths
#guard a_size_without_a_range

/-! ## Where they are applied -/

/-- The widths of the glyphs of a text. -/
def widths (data : ByteArray) (o : TextOptions) (text : List Nat) : Option (List Rat) :=
  (do (← Font.ofFile data).layout #[] text o : Read (List PlacedGlyph)).toOption.map fun line => line.map (·.advance)

/-- spec 064 FR6: glyphs that `palt` changes have the kerning of the font only when that is on (`features_ko#tag-kern/29,36`), and others have it always. -/
def kerning_of_alternates : Bool :=
  let font := fontWith "kana" [0x3042, 0x3044, 0x61] 0 [] (positions := [("kern", pair 1 2 5), ("kern", pair 3 2 7), ("palt", wider 1 1)])
  let of (features : List (String × Nat)) (text : List Nat) := widths font { script := "Kana", features } text
  of [] [0x3042, 0x3044] = some [10, 20] && of [("palt", 1)] [0x3042, 0x3044] = some [16, 20] && of [] [0x61, 0x3044] = some [37, 20] &&
  of [("kern", 0)] [0x61, 0x3044] = some [30, 20]

/-- spec 064 FR6: a line whose ends stand in one line with those of others has `lfbd` at its start and `rtbd` at its end (`features_ko#tag-lfbd`, `features_pt#tag-rtbd`), and a word in capitals has `cpsp`
(`features_ae#tag-cpsp/13`). -/
def features_of_a_place : Bool :=
  let font := fontWith "latn" [0x41, 0x61] 0 [] (positions := [("lfbd", wider 2 1), ("rtbd", wider 2 3), ("cpsp", wider 1 5)])
  let of (startsLine endsLine : Bool) (features : List (String × Nat)) (text : List Nat) := widths font { startsLine, endsLine, features } text
  of false false [] [0x61, 0x61, 0x61] = some [20, 20, 20] && of true false [] [0x61, 0x61, 0x61] = some [21, 20, 20] && of true true [] [0x61, 0x61, 0x61] = some [21, 20, 23] &&
  of false false [] [0x41, 0x41, 0x20, 0x41, 0x61] = some [15, 15, 0, 10, 20] && of false false [("cpsp", 0)] [0x41, 0x41] = some [10, 10] &&
  of false false [("cpsp", 1)] [0x41, 0x61] = some [15, 20]

/-- spec 064 FR6: `rvrn` has single substitutions and nothing else (`features_pt#tag-rvrn`). -/
def first_of_all_puts_one_for_one : Bool :=
  let of (rules : List Test.Rule) := becomes "Latn" "latn" [0x61, 0x62] 2 rules [0x61, 0x62]
  of [⟨"rvrn", [1], [3]⟩] = some [3, 2] && of [⟨"rvrn", [1], [3, 4]⟩] = some [1, 2] && of [⟨"rvrn", [1, 2], [3]⟩] = some [1, 2] && of [⟨"ccmp", [1], [3, 4]⟩] = some [3, 4, 2]

/-- spec 064 FR6: a feature of one character comes before the forms of a script, so that these see its glyph (`features_ae#tag-cv01--cv99/62`). -/
def characters_before_forms : Bool :=
  let rules : List Test.Rule := [⟨"init", [3], [4]⟩, ⟨"cv01", [1], [3]⟩]
  let of (features : List (String × Nat)) := becomes "Arab" "arab" [0x628, 0x62A] 2 rules [0x628, 0x62A] { direction := .leftToRight, features }
  of [("cv01", 1)] = some [4, 2] && of [] = some [1, 2]

/-- spec 064 FR6: the characters with a mirror image are those of OpenType's own list, which has what Unicode 5.1 had (`ompl#`): `(` and `)`, and not U+2220 and U+29A3, a pair that came with Unicode 11. -/
def mirrored_characters_of_the_list : Bool :=
  Registry.mirrored.length = 362 && Registry.mirrored.contains (0x28, 0x29) && !Registry.mirrored.any (·.1 = 0x2220) &&
  becomes "Hebr" "hebr" [0x28, 0x29, 0x5D0] 0 [] [0x28, 0x5D0] { direction := .rightToLeft } = some [3, 2]

/-- spec 064 FR6: in vertical text a character has `vert` or `vrtr` by whether it stands upright, and never both (`features_uz#tag-vert/14`, `features_uz#tag-vrtr/13`). -/
def upright_or_turned : Bool :=
  let rules : List Test.Rule := [⟨"vert", [1], [3]⟩, ⟨"vert", [2], [4]⟩, ⟨"vrtr", [1], [5]⟩, ⟨"vrtr", [2], [6]⟩]
  becomes "Kana" "kana" [0x61, 0x3042] 4 rules [0x61, 0x3042] { direction := .topToBottom } = some [5, 4] &&
  becomes "Kana" "kana" [0x61, 0x3042] 4 rules [0x61, 0x3042] = some [1, 2]

/-- spec 064 FR6: a feature that chooses by chance takes every glyph of its set, each text the same ones from the same start (`features_pt#tag-rand/9`). -/
def numbers_by_chance : Bool :=
  let numbers := (List.range 12).foldl (fun (seed, out) _ => let next := nextByChance seed; (next, out ++ [next % 3])) (1, [])
  numbers.2 = [1, 0, 0, 0, 0, 0, 2, 2, 0, 1, 1, 2]

#guard kerning_of_alternates
#guard features_of_a_place
#guard first_of_all_puts_one_for_one
#guard characters_before_forms
#guard mirrored_characters_of_the_list
#guard upright_or_turned
#guard numbers_by_chance

/-! ## Scripts -/

/-- spec 064 FR6: a vowel or a trailing jamo of old Hangul can be several letters, and they are one syllable with what is around them (`script-hangul#appendix-b-standard-composition-for-old-hangul-jamos`). -/
def jamo_of_several_letters : Bool :=
  let count (kind : String) : Nat := (Scripts.Hangul.jamos.filter (·.1 = kind)).length
  let rules : List Test.Rule := [⟨"ljmo", [1], [6]⟩, ⟨"vjmo", [2], [7]⟩, ⟨"vjmo", [3], [8]⟩, ⟨"tjmo", [4], [9]⟩]
  let of (text : List Nat) := becomes "Hang" "hang" [0x1112, 0x1169, 0x1163, 0x11AB, 0xD638] 4 rules text
  count "leading" = 124 && count "vowel" = 95 && count "trailing" = 141 &&
  of [0x1112, 0x1169, 0x1163, 0x11AB] = some [6, 7, 8, 9] && of [0x1112, 0x1169] = some [5]

/-- spec 064 FR6: the presentation forms of Sinhala are applied together, in the order of the font's lookups (`script-sinhala#shaping-features`). -/
def forms_of_sinhala_together : Bool :=
  let rules : List Test.Rule := [⟨"psts", [1], [2]⟩, ⟨"pres", [2], [3]⟩]
  becomes "Sinh" "sinh" [0x0D9A] 2 rules [0x0D9A] { isOlder := true } = some [3]

/-- spec 064 FR6: on the pages of Myanmar, Buginese and Javanese a cluster has 31 characters at most, so that each vowel behind them is without a letter (`script-use#cluster-length`). -/
def clusters_of_31 : Bool :=
  let circles (script tag : String) (letter vowel count : Nat) : Option Nat :=
    (becomes script tag [letter, vowel, 0x25CC] 0 [] (letter :: List.replicate count vowel) { isOlder := true }).map fun line => (line.filter (· = 3)).length
  circles "Mymr" "mym2" 0x1000 0x102D 30 = some 0 && circles "Mymr" "mym2" 0x1000 0x102D 40 = some 10 &&
  circles "Bugi" "bugi" 0x1A00 0x1A17 30 = some 0 && circles "Bugi" "bugi" 0x1A00 0x1A17 40 = some 10

/-- spec 064 FR6: of the signs `[Ml]` and `[Md]` a stack of Tibetan has one each (`script-tibetan#cluster-analysis`). -/
def signs_of_a_stack : Bool :=
  let of (text : List Nat) := becomes "Tibt" "tibt" [0x0F40, 0x0F7E, 0x0F7F, 0x25CC] 0 [] text { isOlder := true }
  of [0x0F40, 0x0F7E] = some [1, 2] && of [0x0F40, 0x0F7E, 0x0F7F] = some [1, 2, 4, 3]

/-- spec 064 FR6: a mark is valid on a consonant (`script-arabic#handling-invalid-combining-marks`, `script-thai#invalid-combining-marks`): on a digit or a Latin letter's neighbor it has a dotted circle. -/
def marks_on_what_is_no_letter : Bool :=
  let of (script tag : String) (letter mark : Nat) : Bool :=
    let line (text : List Nat) := becomes script tag [letter, mark, 0x25CC, 0x31, 0x2C] 0 [] text { direction := .leftToRight }
    line [letter, mark] = some [1, 2] && line [0x31, mark] = some [4, 3, 2] && line [0x2C, mark] = some [5, 3, 2]
  of "Arab" "arab" 0x628 0x64E && of "Hebr" "hebr" 0x5D0 0x5B4 && of "Syrc" "syrc" 0x712 0x730 && of "Thai" "thai" 0xE01 0xE38

/-- spec 064 FR6; spec 002 FR1: every Sara Am of Lao is a ring and a letter, also on a letter without a mark above it, and the ring goes below every mark above, as in all browsers (`DIFFERENCES.md`). The page leaves it whole for the
font's `ccmp` there (`script-lao#analyze-characters/5`); behind a tone mark the two are one (`script-lao#analyze-characters/7`). -/
def sara_am_of_lao : Bool :=
  let of (characters : List Nat) (text : List Nat) := becomes "Laoo" "lao " characters 1 [⟨"ccmp", [2], [characters.length + 1]⟩] text { direction := .leftToRight }
  let all := [0x0E81, 0x0EB3, 0x0EC8, 0x0ECD, 0x0EB2, 0x0EB4, 0x0EB8]
  of all [0x0E81, 0x0EB3] = some [1, 4, 5] && of all [0x0E81, 0x0EC8, 0x0EB3] = some [1, 4, 3, 5] &&
  of all [0x0E81, 0x0EB4, 0x0EB3] = some [1, 4, 6, 5] && of all [0x0E81, 0x0EB4, 0x0EC8, 0x0EB3] = some [1, 4, 6, 3, 5] &&
  -- a mark below the letter is not passed over, and a part without a glyph is the one for missing characters
  of all [0x0E81, 0x0EB8, 0x0EB3] = some [1, 7, 4, 5] && of [0x0E81, 0x0EB3] [0x0E81, 0x0EB3] = some [1, 0, 0]

/-- spec 064 FR6; spec 002 FR1: marks of Thaana and Lao stand where they are, with a second one of their class, on a space and alone, as in all browsers (`DIFFERENCES.md`). The two pages have a dotted circle for each of these
(`script-thaana#invalid-combining-marks/2,7`, `script-lao#invalid-combining-marks/2,9`). -/
def marks_without_a_circle : Bool :=
  let of (script tag : String) (letter one two : Nat) : Bool :=
    let line (text : List Nat) := becomes script tag [letter, one, two, 0x25CC, 0x20] 0 [] text { direction := .leftToRight }
    line [letter, one, two] = some [1, 2, 3] && line [0x20, one] = some [5, 2] && line [one] = some [2]
  of "Thaa" "thaa" 0x780 0x7A6 0x7A7 && of "Laoo" "lao " 0xE81 0xEB4 0xEB5

/-- spec 064 FR6; spec 002 FR1: lookups of all features go in the order of the font, as in all browsers (`DIFFERENCES.md`). By the pages `ccmp` comes before every other feature (`script-standard#character-composition-and-decomposition/3`),
and `liga` before `clig` (`script-standard#features/9`). A feature that a page requires can be turned off (`script-lao#features/7`). -/
def features_in_the_order_of_the_font : Bool :=
  let all : List (String × String × Nat) := [("Latn", "latn", 0x61), ("Thaa", "thaa", 0x780), ("Laoo", "lao ", 0xE81)]
  all.all fun (script, tag, letter) =>
    let of (rules : List Test.Rule) (features : List (String × Nat)) := becomes script tag [letter] 2 rules [letter] { direction := .leftToRight, features }
    of [⟨"liga", [1], [2]⟩, ⟨"ccmp", [1], [3]⟩] [] = some [2] && of [⟨"ccmp", [1], [3]⟩, ⟨"liga", [1], [2]⟩] [] = some [3] &&
    of [⟨"clig", [1], [2]⟩, ⟨"liga", [1], [3]⟩] [] = some [2] && of [⟨"dlig", [1], [2]⟩, ⟨"ccmp", [1], [3]⟩] [("dlig", 1)] = some [2] &&
    of [⟨"ccmp", [1], [3]⟩] [("ccmp", 0)] = some [1]

/-- spec 064 FR6: a medial Ra of Javanese goes before the base when `pref` made its glyph (`script-javanese#reorder-medial-ra/4,5`), and not for another feature. -/
def medial_ra_of_javanese : Bool :=
  -- the font says that the form is no mark
  let of (tag : String) := shaped (fontWith "java" [0xA984, 0xA9BF, 0xA9BC] 1 [⟨tag, [2], [4]⟩] (marks := (2, 3))) { script := "Java", isOlder := true } [0xA984, 0xA9BF]
  of "pref" = some [4, 1] && of "blwf" = some [1, 4]

#guard jamo_of_several_letters
#guard forms_of_sinhala_together
#guard clusters_of_31
#guard signs_of_a_stack
#guard marks_on_what_is_no_letter
#guard sara_am_of_lao
#guard marks_without_a_circle
#guard features_in_the_order_of_the_font
#guard medial_ra_of_javanese

/-- spec 064 FR6: the sign above numbers of Khmer has a class (`script-khmer#analyze-syllables-and-reorder-characters`), a vowel that nobody writes has no subscript, and a subscript that is in the wrong order stands with its `COENG` on one
circle (`script-khmer#invalid-combining-marks`). -/
def signs_and_subscripts_of_khmer : Bool :=
  let own := [0x1780, 0x1783, 0x17D2, 0x17E1, 0x17D3, 0x25CC, 0x17B4]
  let of (rules : List Test.Rule) (text : List Nat) := becomes "Khmr" "khmr" own 2 rules text
  of [] [0x17E1, 0x17D3] = some [4, 5] && of [] [0x17D3] = some [6, 5] &&
  of [] [0x1780, 0x17D2, 0x1783, 0x17D2, 0x1780] = some [1, 3, 2, 6, 3, 1] &&
  of [⟨"blwf", [3, 1], [8]⟩] [0x1780, 0x17D2, 0x1780] = some [1, 8] &&
  !((of [⟨"blwf", [3, 7], [8]⟩] [0x1780, 0x17D2, 0x17B4]).any (·.contains 8))

/-- spec 064 FR6: a letter that never joins has `isol` in a script whose letters do (`features_fj#tag-isol`), and no other form. -/
def a_hamza_alone : Bool :=
  let rules : List Test.Rule := ["isol", "init", "medi", "fina"].zipIdx.map fun (tag, k) => ⟨tag, [1], [3 + k]⟩
  becomes "Arab" "arab" [0x621, 0x628] 4 rules [0x628, 0x621, 0x628] { direction := .leftToRight } = some [2, 3, 2]

/-- spec 064 FR6: a Ra that goes before the base is passed over in the search for that, wherever it stands (`script-malayalam#identify-key-positions-inside-syllable`), and a syllable has one of them
(`script-malayalam#indic-clusters-are-subject-to-the-following-constraints`). -/
def one_ra_before_the_base : Bool :=
  let of (text : List Nat) := becomes "Mlym" "mlm2" [0x0D15, 0x0D30, 0x0D4D, 0x0D32] 2 [⟨"pref", [3, 2], [5]⟩, ⟨"blwf", [3, 4], [6]⟩] text
  of [0x0D15, 0x0D4D, 0x0D30, 0x0D4D, 0x0D32] = some [5, 1, 6] && of [0x0D15, 0x0D4D, 0x0D32, 0x0D4D, 0x0D30] = some [5, 1, 6] &&
  of [0x0D15, 0x0D4D, 0x0D30, 0x0D4D, 0x0D30] = some [5, 1, 3, 2]

#guard signs_and_subscripts_of_khmer
#guard a_hamza_alone
#guard one_ra_before_the_base

end Fonts.Script.PagesTest
