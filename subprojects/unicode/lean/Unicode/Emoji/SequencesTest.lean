import Unicode.Casing.Mappings
import Unicode.Emoji.Sequences
import Unicode.Properties.PointSets

/-!
# The grammar of emoji, by examples and for all recommended ones (UTS #51)

For each definition a text that keeps it and one that doesn't. The characters' properties are those of `emoji-data.txt`, and the answers are the text's: they were written before any program had run on them (spec 006 DEC-27).
-/

namespace Unicode.EmojiTest

open Database PointSets

/-- The flag of England as tags behind U+1F3F4, without the end: `gbeng`. -/
private def england : List Nat := [0x1F3F4, 0xE0067, 0xE0062, 0xE0065, 0xE006E, 0xE0067]

/-- Some letters and digits as tags. -/
private def tagged (base : Nat) (tags : String) : List Nat := base :: tags.toList.map (fun c => c.toNat + 0xE0000) ++ [0xE007F]

/-- spec 061 FR10: UTS #51 ED-3, ED-8a and ED-9a, §1.4.3/prose-1 to §1.4.3/prose-9: an emoji character, one that is shown as text by default, the same with each selector, a letter with the selector, and a selector alone. [UTS #51: 1.4.3/prose-1/1, prose-6/1] -/
theorem characters_and_selectors :
    [[0x1F600], [0x2639], [0x2639, 0xFE0F], [0x2639, 0xFE0E], [0x61], [0x61, 0xFE0F], [0xFE0F], []].map reference.emojiForm? = [some .character, some .character, some .presentation, none, none, none, none, none] ∧
    [[0x2639, 0xFE0F], [0x2639, 0xFE0E], [0x61, 0xFE0F], [0x2639]].map (fun t => (reference.isPresentationSequence emojiPresentationSelector t, reference.isPresentationSequence textPresentationSelector t)) = [(true, false), (false, true), (false, false), (false, false)] := by
  decide +kernel

/-- spec 061 FR10: UTS #51 ED-14c, §1.4.5/prose-12 and §1.4.5/prose-13: a digit, `#` or `*` with the selector and U+20E3; a letter so, and one without the selector, are none; and without U+20E3 it is a character with the selector. -/
theorem keycaps :
    [[0x23, 0xFE0F, 0x20E3], [0x2A, 0xFE0F, 0x20E3], [0x30, 0xFE0F, 0x20E3], [0x39, 0xFE0F, 0x20E3], [0x41, 0xFE0F, 0x20E3], [0x23, 0x20E3], [0x23, 0xFE0F]].map reference.emojiForm? = [some .keycap, some .keycap, some .keycap, some .keycap, none, none, some .presentation] := by
  decide +kernel

/-- spec 061 FR10: UTS #51 ED-13, §1.4.4/prose-8, §1.4.4/prose-9, §2.4/requirement-5, §2.4/prose-5, §2.4/prose-6 and §2.4.1/requirement-1: a hand with a modifier; a dog with one, which is no base; a modifier alone; and a hand with the selector, or a letter, between it and the modifier. [UTS #51: 1.4.4/prose-1, prose-4, prose-5; 2.4/requirement-2/1, 2, requirement-5/1, 2, 4, 5, prose-6/1, 2; 2.4.1/requirement-1/1, 2] -/
theorem modifiers :
    [[0x1F44B, 0x1F3FD], [0x270C, 0x1F3FC], [0x1F436, 0x1F3FD], [0x1F3FD], [0x270C, 0xFE0F, 0x1F3FC], [0x270C, 0x61, 0x1F3FC]].map reference.emojiForm? = [some .modifier, some .modifier, none, some .character, none, none] ∧
    (reference.emojiElement? [0x270C, 0x61, 0x1F3FC], reference.emojiElement? [0x1F436, 0x1F3FD]) = (some (.character, [0x61, 0x1F3FC]), some (.character, [0x1F3FD])) := by
  decide +kernel

/-- spec 061 FR10: UTS #51 ED-14, §1.4.5/prose-1 to §1.4.5/prose-3, §1.4.5/prose-5 and §2.7.1/table-1, its third row: two regional indicators; one of them, which is a character and no flag; three, one with a letter, and two with the selector between them. [UTS #51: 1.4.5/prose-2, prose-3] -/
theorem flags :
    [[0x1F1FA, 0x1F1F3], [0x1F1FA], [0x1F1FA, 0x1F1F3, 0x1F1FA], [0x1F1FA, 0x41], [0x1F1FA, 0xFE0F, 0x1F1F3]].map reference.emojiForm? = [some .flag, some .character, none, none, none] := by
  decide +kernel

/-- spec 061 FR10: UTS #51 ED-14a, §1.4.5/prose-6 to §1.4.5/prose-9, §1.4.5/requirement-1 and §C.1.3/table-1: a flag with five tags; the same without the end; tags without a base, with a letter for it and with a flag for it; the end without a tag, and one in the middle; and a base with a modifier or with the selector. [UTS #51: 1.5/requirement-5/2; c.1.3/table-1] -/
theorem tags :
    [england ++ [0xE007F], england, tagged 0x1F3F4 "" , tagged 0x41 "usca", (tagged 0x41 "usca").drop 1, [0xE0075, 0xE0073], [0x1F1FA, 0x1F1F3, 0xE0061, 0xE007F], [0x1F3F4, 0xE0067, 0xE007F, 0xE0062, 0xE007F], [0x1F44B, 0x1F3FD, 0xE0061, 0xE007F], [0x2639, 0xFE0F, 0xE0061, 0xE007F]].map
      reference.emojiForm? = [some .tag, none, none, none, none, none, none, none, some .tag, some .tag] := by
  decide +kernel

/-- spec 061 FR10: UTS #51 ED-15a, ED-16 and ED-17, §1.4.5/prose-15 to §1.4.5/prose-23, and §2.5/requirement-1: a family of three; a joiner at the end, at the beginning, two of them, and one before a letter; and sequences whose elements are a character with the selector and a flag. [UTS #51: 1.4.5/prose-20; 2.5/requirement-1/1, 2] -/
theorem joined :
    [[0x1F468, 0x200D, 0x1F469, 0x200D, 0x1F467], [0x1F468, 0x200D], [0x200D, 0x1F468], [0x1F468, 0x200D, 0x200D, 0x1F469], [0x1F468, 0x200D, 0x61], [0x1F468, 0x1F469], [0x1F3F3, 0xFE0F, 0x200D, 0x1F308], [0x1F1FA, 0x1F1F3, 0x200D, 0x1F468]].map reference.emojiForm? =
      [some .zwj, none, none, none, none, none, some .zwj, some .zwj] := by
  decide +kernel

/-- spec 061 FR10: UTS #51 §2.5/requirement-2: what is shown of a sequence with joiners without a glyph for it is each of its elements; and §2.7.1/table-1, its last rows: a selector for text in one of them parts it, and no sequence is there any more. [UTS #51: 2.5/requirement-2/1] -/
theorem elements_of_joined :
    (reference.emojiElements? 5 [0x1F468, 0x1F3FD, 0x200D, 0x1F91D, 0x200D, 0x1F468, 0x1F3FB]) = some [(.modifier, [0x1F468, 0x1F3FD]), (.character, [0x1F91D]), (.modifier, [0x1F468, 0x1F3FB])] ∧
    reference.emojiForm? [0x1F441, 0xFE0E, 0x200D, 0x1F5E8, 0xFE0F] = none := by
  decide +kernel

/-- spec 061 FR10: UTS #51 ED-17a to ED-19 and §1.4.6/table-1, §1.4.5/prose-25 to §1.4.5/prose-28: first those whose emoji characters are all qualified, by default, by the selector or by a modifier; then those of which only the first one is; then those of which not even that is, and a keycap that misses its selector, which the
property has too (§1.4.6/prose-14); then components by themselves; and a letter. [UTS #51: 1.4.5/prose-27; 1.4.6/prose-14/3, 4] -/
theorem qualifications :
    [[0x1F600], [0x2639, 0xFE0F], [0x1F441, 0xFE0F, 0x200D, 0x1F5E8, 0xFE0F], [0x23, 0xFE0F, 0x20E3], [0x1F1FA, 0x1F1F3], [0x270C, 0x1F3FC], england ++ [0xE007F]].map reference.emojiQualification? = .replicate 7 (some .full) ∧
    [[0x1F441, 0xFE0F, 0x200D, 0x1F5E8], [0x1F468, 0x200D, 0x2764, 0x200D, 0x1F468]].map reference.emojiQualification? = .replicate 2 (some .minimal) ∧
    [[0x2639], [0x1F441, 0x200D, 0x1F5E8, 0xFE0F], [0x1F441, 0x200D, 0x1F5E8], [0x23, 0x20E3]].map reference.emojiQualification? = .replicate 4 (some .none) ∧
    [[0x1F3FB], [0x1F9B0], [0x61], [0x41, 0x20E3]].map reference.emojiQualification? = [some .component, some .component, none, none] := by
  decide +kernel

/-- spec 061 FR10: UTS #51 §1.4.5/prose-8: the first and the last of the tags and what stands beside them; the tags of capital letters are some of them, and a flag with these is well-formed and not valid. [UTS #51: 1.4.5/prose-8/1, 3, 4] -/
theorem ends_of_tags :
    [0xE001F, 0xE0020, 0xE0041, 0xE005A, 0xE007E, 0xE007F].map isTag = [false, true, true, true, true, false] ∧
    (reference.emojiForm? (tagged 0x1F3F4 "GBENG"), reference.isValidTagged (fun _ => true) (tagged 0x1F3F4 "GBENG"), reference.isValidTagged (fun _ => true) (tagged 0x1F3F4 "gbeng")) = (some .tag, false, true) := by
  decide +kernel

/-- spec 061 FR10: UTS #51 §1.4.8/requirement-1: each version has its own emoji: 18.0.0 has some that are none in 17.0.0, and every one of that. U+265F, the example of the text, has been one since 11.0, and is one in both. [UTS #51: 1.4.8/requirement-1/1, 2; explains: 1.4.8/requirement-1/3] -/
theorem emoji_by_version :
    (let emoji (db : Database) := db.classesTable.within (Gen.isEmojiOfClass.bits (Nat.beq · 1)); less (emoji v17_0_0) (emoji v18_0_0) = 0 ∧ less (emoji v18_0_0) (emoji v17_0_0) ≠ 0) ∧ (v17_0_0.isEmoji 0x265F, v18_0_0.isEmoji 0x265F) = (true, true) := by
  decide +kernel

/-- spec 061 FR10: UTS #51 §1.4.8: the capital M in a circle has a selector for emoji, and the small one has none, so what is an emoji is none in lower case. [UTS #51: 1.4.8/prose-2, prose-3, requirement-2/1, 2, table-1] -/
theorem lower_case_of_an_emoji :
    (reference.toLowercase [0x24C2, 0xFE0F], reference.emojiForm? [0x24C2, 0xFE0F], reference.emojiForm? [0x24DC, 0xFE0F]) = ([0x24DC, 0xFE0F], some .presentation, none) ∧ (reference.variation? 0x24C2 0xFE0F, reference.variation? 0x24DC 0xFE0F) = (some .emojiStyle, none) := by
  decide +kernel

/-- spec 061 FR10: UTS #51 Annex B, §annex-b/prose-2 and §annex-b/prose-3: with the regions of the locale data, in which AN is a deprecated one and UN and EU are two groups of countries: a flag of each, and none of ZZ, which is no region, or of a single letter. [UTS #51: 1.4.5/prose-4/1; 1.5/requirement-5/2; annex-b/prose-2/1, 2] -/
theorem valid_flags :
    (let isRegion (own : List Nat) : Bool := ["US", "AN", "UN", "EU"].any fun r => r.toList.map Char.toNat == own
     [[0x1F1FA, 0x1F1F8], [0x1F1E6, 0x1F1F3], [0x1F1FA, 0x1F1F3], [0x1F1EA, 0x1F1FA], [0x1F1FF, 0x1F1FF], [0x1F1FA]].map (reference.isValidFlag isRegion)) = [true, true, true, true, false, false] := by
  decide +kernel

/-- spec 061 FR10: UTS #51 Annex C, §C.1/1, §C.1/2, §C.1.1/table-1 and §C.1.2/table-1, with seven parts of countries that the locale data have: the seven rows of the first table, and the four of the second: no part `ushuh` of the United States, no country `uk`, California behind a base that is no flag, and both at once. And §annex-c/requirement-1:
one with 31 tags is too long, whatever it is said to be. [UTS #51: c.1/1/1 to 5; 1.5/requirement-5/2; annex-c/prose-1/1, 2, requirement-1/1; c.1.1/table-1; c.1.2/requirement-1/1, table-1] -/
theorem valid_tags :
    (let isSubdivision (own : List Nat) : Bool := ["gbeng", "gbsct", "gbwls", "usca", "caon", "chzh", "frnor"].any fun r => r.toList.map Char.toNat == own
     ["gbeng", "gbsct", "gbwls", "usca", "caon", "chzh", "frnor", "ushuh", "uksct"].map (fun t => reference.isValidTagged isSubdivision (tagged 0x1F3F4 t)) = .replicate 7 true ++ .replicate 2 false ∧
      (reference.isValidTagged isSubdivision (tagged 0x1F44B "usca"), reference.isValidTagged isSubdivision (tagged 0x1F479 "olvikan"), reference.isValidTagged isSubdivision england) = (false, false, false)) ∧
    [30, 31].map (fun n => reference.isValidTagged (fun _ => true) (tagged 0x1F3F4 (String.ofList (.replicate n 'a')))) = [true, false] ∧ reference.isValidTagged (fun _ => true) (tagged 0x1F3F4 "US") = false := by
  decide +kernel

/-- spec 061 FR10: UTS #51 §2.7.1/table-1, by its rows: a character may have a selector where the two are in the list of valid sequences; a flag and a hand with a tone have none, before the second character or behind it, and are shown as emoji by themselves, whatever the style of the hand alone is; a sequence with joiners may have some, and a selector for text
breaks it. [UTS #51: 2.7.1/table-1] -/
theorem selectors_in_sequences :
    [(0x2639, 0xFE0F), (0x2639, 0xFE0E), (0x1F600, 0xFE0F), (0x61, 0xFE0F)].map (fun (c, s) => (reference.variation? c s).isSome) = [true, true, false, false] ∧
    [[0x1F1FA, 0xFE0F, 0x1F1F3], [0x1F1FA, 0x1F1F3, 0xFE0F], [0x270C, 0xFE0F, 0x1F3FC], [0x270C, 0x1F3FC, 0xFE0F]].map reference.emojiForm? = .replicate 4 none ∧
    [[0x1F1FA, 0x1F1F3], [0x270C, 0x1F3FC], [0x270C]].map (reference.isShownAsEmoji .default) = [true, true, false] ∧
    [[0x1F3F3, 0xFE0F, 0x200D, 0x1F308], [0x1F3F3, 0x200D, 0x1F308], [0x1F3F3, 0xFE0E, 0x200D, 0x1F308]].map reference.emojiForm? = [some .zwj, some .zwj, none] := by
  decide +kernel

/-- spec 061 FR10: UTS #51 §C.1/2, its fourth and its last sentence, and §annex-c/requirement-1: a part of a country is written without the hyphen of ISO 3166-2, and a country of two letters is no part of one. [UTS #51: c.1/2/4, 9; explains: c.1/2/1 to 3, 5 to 8] -/
theorem codes_of_tags :
    (let isSubdivision (own : List Nat) : Bool := ["gbsct", "gb-sct"].any fun r => r.toList.map Char.toNat == own
     ["gbsct", "gb-sct", "gb"].map (fun t => reference.isValidTagged isSubdivision (tagged 0x1F3F4 t)) = [true, false, false]) := by
  decide +kernel

/-! ## All recommended ones (§1.4.6) -/

/-- What form a string of a list has. -/
private def formOf : EmojiSequence → List EmojiForm
  | .basicEmoji => [.character, .presentation]
  | .keycap => [.keycap]
  | .modifier => [.modifier]
  | .flag => [.flag]
  | .tag => [.tag]
  | .zwj => [.zwj]

/-- spec 061 FR10: UTS #51 ED-20 to ED-25 and ED-18: each recommended emoji is one by the grammar, of the form that its list is for, and is fully qualified, but for the nine components that are recommended by themselves. [UTS #51: 1.4.6/prose-2, prose-7/2, prose-8/2, prose-9/2, prose-10/2, prose-12/2, prose-13/1; a.1/table-1] -/
theorem recommended_emoji :
    (reference.emoji.toList.all fun (s, n) => (reference.emojiForm? s).any (formOf (.ofNat (n - 1))).contains && (reference.emojiQualification? s == some .full || reference.emojiQualification? s == some .component)) = true ∧
    (reference.emoji.toList.filter fun (s, _) => reference.emojiQualification? s == some .component).map (·.1) = [[0x1F3FB], [0x1F3FC], [0x1F3FD], [0x1F3FE], [0x1F3FF], [0x1F9B0], [0x1F9B1], [0x1F9B2], [0x1F9B3]] := by
  decide +kernel

/-- spec 061 FR10: UTS #51 ED-20, §1.4.6/requirement-3, §1.4.6/requirement-4 and §1.4.6/prose-4: the basic emoji are those that are shown as emoji by default, but for the regional indicators, and the hair components among them; and those that aren't, with the selector, where that is a valid sequence. The other components are none. [UTS #51: 1.4.1/prose-6; 1.4.6/prose-2, requirement-3/2, requirement-4/2; explains: 1.4.6/requirement-3/1, requirement-4/1] -/
theorem basic_emoji :
    (let basic := reference.emoji.toList.filter fun (_, n) => EmojiSequence.ofNat (n - 1) == .basicEmoji
     points (basic.filterMap fun (s, _) => match s with | [c] => some c | _ => none) = less (havingOne Gen.isEmojiPresentationOfClass) (range 0x1F1E6 0x1F1FF) ∧
      points (basic.filterMap fun (s, _) => match s with | [c, 0xFE0F] => some c | _ => none) =
        points ((reference.variations.toList.filterMap fun (s, n) => match s, n with | [c, 0xFE0F], 2 => some c | _, _ => none).filter fun c => !reference.isEmojiPresentation c && !(Nat.blt c 0x80)) ∧
      basic.all (fun (s, _) => s.length == 1 || s.getLast? == some 0xFE0F) = true) ∧
    [0x20E3, 0x1F1E6, 0xE0020, 0x200D, 0xFE0F].map (fun c => (reference.isEmojiComponent c, reference.emojiSequence? [c])) = .replicate 5 (true, none) := by
  decide +kernel

/-- spec 061 FR10: UTS #51 ED-21 and §1.4.6/prose-6: all twelve keycaps are recommended. §2.9/prose-7 and §2.10/prose-2: four of the sequences with joiners have a colored square behind the joiner, and 108 end with an arrow to the right. §2.6.2/prose-3 and §2.6.2/prose-4: both orders of two tones are recommended. [UTS #51: 1.4.5/prose-14; 1.4.6/prose-5] -/
theorem numbers_of_recommended_emoji :
    (let of (list : EmojiSequence) := (reference.emoji.toList.filter fun (_, n) => EmojiSequence.ofNat (n - 1) == list).map (·.1)
     of .keycap = ([0x23, 0x2A] ++ (List.range 10).map (· + 0x30)).map (fun c => [c, 0xFE0F, 0x20E3]) ∧
      ((of .zwj).filter fun s => match s.reverse with | c :: 0x200D :: _ => c == 0x2B1B || c == 0x2B1C || (0x1F7E5 ≤ c && c ≤ 0x1F7EB) | _ => false).length = 4 ∧
      ((of .zwj).filter fun s => match s.reverse with | 0xFE0F :: 0x27A1 :: 0x200D :: _ => true | _ => false).length = 108) ∧
    [[0x1F468, 0x1F3FD, 0x200D, 0x1F91D, 0x200D, 0x1F468, 0x1F3FB], [0x1F468, 0x1F3FB, 0x200D, 0x1F91D, 0x200D, 0x1F468, 0x1F3FD]].map reference.emojiSequence? = [some .zwj, some .zwj] := by
  decide +kernel

/-! ## Styles (§4) -/

/-- spec 061 FR10: UTS #51 §4/prose-3 to §4/prose-5, §4.1/prose-1, §1.4.3/prose-5 and §1.4.3/prose-10: what is an emoji and is shown as text by default can have both selectors, each of them in the list of valid sequences; only emoji are in it; and a character of each of the three categories. [UTS #51: 1.4.1/prose-1, prose-2; 1.4.2/requirement-1, prose-1, requirement-2, prose-3; 4/requirement-2/3, prose-4, requirement-4, prose-5/1 to 4; 4.1/prose-1/1 to 3; a.1/table-1] -/
theorem styles :
    (let list (style : Nat) := points (reference.variations.toList.filterMap fun (s, n) => match s with | [c, _] => if n == style then some c else none | _ => none)
     list 1 = list 2 ∧ less (less (havingOne Gen.isEmojiOfClass) (havingOne Gen.isEmojiPresentationOfClass)) (list 2) = 0 ∧ less (list 2) (havingOne Gen.isEmojiOfClass) = 0) ∧
    [0x1F600, 0x2639, 0x61].map (fun c => (reference.isEmoji c, reference.isEmojiPresentation c)) = [(true, true), (true, false), (false, false)] := by
  decide +kernel

/-- spec 061 FR10: UTS #51 §4/requirement-2, §4.2/requirement-1 and §4.2/table-1: a frowning face, which is text by default, a watch, which is an emoji by default, a grinning face, for which no sequence has a style as text, and a letter: by default, and with a locale that asks for emoji and for text. And a selector decides before the locale does, where the two are a
valid sequence. [UTS #51: 4/requirement-2/1; 4.2/requirement-1/1, 2, table-1; explains: 4/requirement-2/2, 4] -/
theorem styles_by_locale :
    ["default", "emoji", "text", "x", ""].map EmojiStyle.ofKey? = [some .default, some .emoji, some .text, none, none] ∧
    [[0x2639], [0x231A], [0x1F600], [0x61]].map (fun t => [EmojiStyle.default, .emoji, .text].map (reference.isShownAsEmoji · t)) = [[false, true, false], [true, true, false], [true, true, true], [false, false, false]] ∧
    [[0x2639, 0xFE0F], [0x231A, 0xFE0E], [0x61, 0xFE0F]].map (fun t => [EmojiStyle.default, .emoji, .text].map (reference.isShownAsEmoji · t)) = [[true, true, true], [false, false, false], [false, false, false]] := by
  decide +kernel

/-- spec 061 FR10: UTS #51 §4.3/prose-2 and §4.3/prose-3: two codes of scripts ask for a style, and no other one does. [UTS #51: 4.3/prose-2, prose-3] -/
theorem styles_by_script : ["Zsye", "Zsym", "Latn", "Zyyy"].map EmojiStyle.ofScript? = [some .emoji, some .text, none, none] := by decide +kernel

/-- spec 061 FR10: UTS #51 §2.6/table-1 and §2.6.2/prose-8: each of the eight characters that show several people can have each of the five tones, and all forty are recommended. And §2.6.2/table-1: three groups of two people with two tones, a medium and a dark one, are. [UTS #51: 2.6.2/table-1, prose-8/1; explains: 2.6.2/prose-8/2] -/
theorem groups_of_people :
    ([0x1F91D, 0x1F46F, 0x1F93C, 0x1F46B, 0x1F46C, 0x1F46D, 0x1F48F, 0x1F491].all fun c => (List.range 5).all fun i => reference.emojiSequence? [c, 0x1F3FB + i] == some .modifier) = true ∧
    [[0x1F469, 0x1F3FD, 0x200D, 0x1F91D, 0x200D, 0x1F469, 0x1F3FF], [0x1F9D1, 0x1F3FD, 0x200D, 0x1F91D, 0x200D, 0x1F9D1, 0x1F3FF], [0x1FAF1, 0x1F3FD, 0x200D, 0x1FAF2, 0x1F3FF]].map reference.emojiSequence? = .replicate 3 (some .zwj) := by
  decide +kernel

end Unicode.EmojiTest
