import Unicode.Casing.Text

/-!
# Tests of case

Each context and each language with texts that have it and texts that miss it, the examples of the standard, and laws that
wrong functions would break.
-/

namespace Unicode.CasingTest

open Unicode Database

/-! ## Contexts and languages -/

/-- spec 061 FR8: a capital sigma at the end of a word has the final form, and in a word or alone the other one. What is
case-ignorable, as the marks and the point here, is no end. U+0345 is cased and case-ignorable: alone before or after a sigma
it is as if nothing was there, and the capital alpha behind it counts (§3.13.1). -/
theorem final_sigma_by_its_word :
    "ΟΔΥΣΣΕΥΣ".lowercase = "οδυσσευς" ∧ "ΑΣ ΣΑ Σ".lowercase = "ας σα σ" ∧ "ΑΣ\u0301.".lowercase = "ας\u0301." ∧
    "ΑΣ.Α".lowercase = "ασ.α" ∧ "Α.Σ".lowercase = "α.ς" ∧ "\u0345Σ".lowercase = "\u0345σ" ∧
    "Α\u0345Σ".lowercase = "α\u0345ς" ∧ "ΑΣ\u0345".lowercase = "ας\u0345" ∧ "ΑΣ\u0345Α".lowercase = "ασ\u0345α" := by
  decide +kernel

/-- spec 061 FR8: in Lithuanian an i keeps its dot under an accent, also where a mark below is between the two, or two of
them, and capitals have none. [Unicode Standard: 3.13/prose-6] -/
theorem lithuanian_dots :
    "I\u0300J\u0301".lowercase "lt" = "i\u0307\u0300j\u0307\u0301" ∧ "I\u0323\u0301".lowercase "lt" = "i\u0307\u0323\u0301" ∧
    "IJ\u0323".lowercase "lt" = "ij\u0323" ∧ "\u00CC\u00CD\u0128".lowercase "lt" = "i\u0307\u0300i\u0307\u0301i\u0307\u0303" ∧
    "i\u0307\u0300".uppercase "lt" = "I\u0300" ∧ "i\u0323\u0323\u0307".uppercase "lt" = "I\u0323\u0323" ∧ "a\u0307".uppercase "lt" = "A\u0307" ∧
    "I\u0300".lowercase = "i\u0300" ∧ "i\u0307\u0300".uppercase = "I\u0307\u0300" := by
  decide +kernel

/-- spec 061 FR8: in Turkish and in Azerbaijani, I with and without a dot are two letters. A dot above after a capital I makes
it the one with the dot, unless something else that stands above is between them. [Unicode Standard: 3.13/prose-5; 3.13.2/requirement-1/3] -/
theorem turkic_letters :
    ∀ language ∈ ["tr", "az"], "ılık ILIK İ".uppercase language = "ILIK ILIK İ" ∧ "ilik".uppercase language = "İLİK" ∧
      "ILIK İ".lowercase language = "ılık i" ∧ "I\u0307I\u0323\u0307".lowercase language = "ii\u0323" ∧
      "I\u0301\u0307".lowercase language = "ı\u0301\u0307" ∧ "J\u0307".lowercase language = "j\u0307" := by
  decide +kernel

/-- spec 061 FR8: without a language, and with one that has no rules of its own, İ loses nothing: it is an i and a dot. -/
theorem other_languages :
    "İI".lowercase = "i\u0307i" ∧ "İI".lowercase "de" = "i\u0307i" ∧ "ßﬁŉ".uppercase = "SSFIʼN" ∧ "ẞ".lowercase = "ß" := by
  decide +kernel

/-! ## Title case -/

def titlecase (words : List String) (language : Option String := none) : String :=
  ofCodePoints (reference.titlecaseWords (words.map String.codePoints) language)

/-- spec 061 FR8: the first cased character of a word gets title case and the ones after it lower case; what is before it
stays (R3). The digraph U+01C6 has a title case of its own. A sigma is final by what is after it in the text, in whatever
word, and a dot above goes in Turkish when a capital I is before it in the text, in whatever word. -/
theorem words_in_title_case :
    titlecase ["hello", " ", "WORLD"] = "Hello World" ∧ titlecase ["'", "twas", " ", "3RD"] = "'Twas 3Rd" ∧
    titlecase ["ǆungla"] = "ǅungla" ∧ titlecase ["ßa"] = "Ssa" ∧ titlecase ["ΑΣ", " ", "ΑΣ", "Α"] = "Ας ΑσΑ" ∧ titlecase [] = "" ∧
    titlecase ["I", "\u0345\u0307"] "tr" = "I\u0399" ∧ titlecase ["", "a", "", "bC"] = "ABc" := by
  decide +kernel

/-! ## What case a text has -/

/-- Spaces are words of their own here, which is all that these texts need. -/
def words (text : List Nat) : List (List Nat) :=
  text.foldr (init := []) fun c words => match words with
    | word :: rest => if c = 0x20 ∨ word.head? = some 0x20 then [c] :: words else (c :: word) :: rest
    | [] => [[c]]

/-- What table 3-18 says of a text: whether it is in lower, upper and title case. -/
def cases (s : String) : Bool × Bool × Bool :=
  let text := s.codePoints
  (reference.isLowercaseText text, reference.isUppercaseText text, reference.isTitlecaseText words text)

/-- spec 061 FR8: table 3-18, and what §3.13.4 says of digits, of `isCased` and of folded texts. [Unicode Standard: 3.13.4/prose-16/1, 2, prose-17/1, 2, table-1, prose-19/1, 2] -/
theorem table_3_18 :
    ["m", "mira lund", "k7", "8"].all (fun s => (cases s).1) = true ∧
    ["M", "MIRA LUND", "K7", "8"].all (fun s => (cases s).2.1) = true ∧
    ["M", "Mira Lund", "K7", "8"].all (fun s => (cases s).2.2) = true ∧
    cases "Mira Lund" = (false, false, true) ∧ cases "mira lund" = (true, false, false) ∧
    ["408", "mno", "K70"].map (fun s => reference.isCasedText words s.codePoints) = [false, true, true] ∧
    ["gruss", "gru\u00DF", "Gruss"].map (fun s => reference.isCasefoldedText s.codePoints) = [true, false, false] := by
  decide +kernel

/-- spec 061 FR8: a text is taken in NFD (§3.13.4): U+01F0, which has no capital of its own and is folded to two characters,
is j and a caron, and these are folded. A letter of Georgian has a capital and no title case of its own, and that is enough to
be cased. [Unicode Standard: 3.13.4/prose-3/2] -/
theorem cases_are_of_nfd :
    cases "\u00C5" = (false, true, true) ∧ cases "\u01F0" = (true, false, false) ∧
    reference.toUppercase "\u01F0".codePoints = "J\u030C".codePoints ∧ reference.isCasefoldedText "\u01F0".codePoints = true ∧
    reference.isCasedText words "\u10D0".codePoints = true := by
  decide +kernel

/-! ## Matching -/

/-- spec 061 FR8: each way of matching with a pair that it finds and the one before it does not: letters in two cases, the
same letter with its ring apart (the example of §3.13.5), U+3386 SQUARE MB, and a soft hyphen. [Unicode Standard: 3.13.5/requirement-5/3] -/
theorem ways_of_matching :
    let ways (s t : String) := [CaselessMatching.default, .canonical, .compatibility, .identifier].map (s.isCaselessMatch t ·)
    ways "Fuß" "FUSS" = [true, true, true, true] ∧ ways "\u00C5" "a\u030A" = [false, true, true, true] ∧
    ways "\u3386" "mb" = [false, false, true, true] ∧ ways "so\u00ADft" "SOFT" = [false, false, false, true] ∧
    ways "a" "b" = [false, false, false, false] := by
  decide +kernel

/-- spec 061 FR8: U+0345 is why D145 decomposes a text before it folds it: folded first, it stands in front of the accent. [Unicode Standard: 3.13.5/requirement-2/1, 2; explains: 3.13.5/requirement-2/3] -/
theorem decomposed_before_folding :
    let (s, t) := ("\u03B1\u0345\u0301", "\u03B1\u0301\u0345")
    s.isEquivalentTo t = true ∧ s.isCaselessMatch t .canonical = true ∧
    s.casefold.isEquivalentTo t.casefold = false ∧
    (reference.toCasefold [0x3B1, 0x345, 0x301], reference.toCasefold [0x3B1, 0x301, 0x345]) = ([0x3B1, 0x3B9, 0x301], [0x3B1, 0x301, 0x3B9]) ∧
    reference.caselessKey .canonical [0x3B1, 0x345, 0x301] = reference.caselessKey .canonical [0x3B1, 0x301, 0x345] := by
  decide +kernel

/-- spec 061 FR8: what identifiers are folded to is in NFC at last (R5). -/
theorem identifiers_are_composed : reference.toNFKCCasefold "A\u030A".codePoints = "\u00E5".codePoints := by decide +kernel

/-- spec 061 FR8: with the foldings of Turkic languages an I matches the letter without a dot. -/
theorem turkic_matching :
    ("I".isCaselessMatch "i", "I".isCaselessMatch "ı") = (true, false) ∧
    ("I".isCaselessMatch "i" .default true, "I".isCaselessMatch "ı" .default true) = (false, true) ∧
    "İ".isCaselessMatch "i" .default true = true ∧ "İ".isCaselessMatch "i" = false := by
  decide +kernel

/-! ## What the laws refuse -/

/-- spec 061 FR8, spec 005 FR13: §3.13.3 says that a text and its upper case are folded to the same. Of U+0131 it is not so,
and that is why `toCasefold_toUppercase` leaves it out; with the foldings of Turkic languages it is so of this letter, and not
of i. [Unicode Standard: 3.13.3/prose-2] -/
theorem upper_case_that_does_not_match :
    ("ı".isCaselessMatch "ı".uppercase, "i".isCaselessMatch "i".uppercase) = (false, true) ∧
    ("ı".isCaselessMatch "ı".uppercase .default true, "i".isCaselessMatch "i".uppercase .default true) = (true, false) ∧
    (reference.toUppercase [0x131], reference.toCasefold [0x131], reference.toCasefold [0x49]) = ([0x49], [0x131], [0x69]) := by
  decide +kernel

/-- spec 061 FR20, spec 005 FR13: lower case in the place of folding would break `casefold_casefold`'s use: a small and a
final sigma would not match, and letters of Cherokee are folded to their capitals. -/
theorem lower_case_is_no_folding :
    ("ς".lowercase == "σ".lowercase, "ς".casefold == "σ".casefold) = (false, true) ∧
    ("\uAB70".casefold, "\u13A0".casefold) = ("\u13A0", "\u13A0") ∧ "\u13A0".lowercase = "\uAB70" := by
  decide +kernel

/-- spec 061 FR7: the version is an argument: a letter that got its capital with 18.0.0. -/
theorem versions_of_case : "\u0277".uppercase none v17_0_0 = "\u0277" ∧ "\u0277".uppercase ≠ "\u0277" := by decide +kernel

end Unicode.CasingTest
