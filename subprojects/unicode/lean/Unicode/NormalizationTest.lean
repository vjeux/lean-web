import Unicode.Normalization.Concatenation
import Unicode.Normalization.StreamSafe

/-!
# Test cases for normalization

The examples of UAX #15 and of chapter 3, and what the theorems about the forms refuse. `unicode/normalization` runs all of
`NormalizationTest.txt`.
-/

namespace Unicode.NormalizationTest

open Database

/-- What the four forms make of a text, in the order NFD, NFC, NFKD, NFKC. -/
def forms (text : List Nat) : List (List Nat) := [Form.nfd, .nfc, .nfkd, .nfkc].map (reference.normalize · text)

/-- What two forms make of a text whose compatibility forms are the same ones. -/
def both (nfd nfc : List Nat) : List (List Nat) := [nfd, nfc, nfd, nfc]

/-! ## The examples of the texts -/

/-- spec 061 FR2: UAX #15, table 6, the examples from a to k. [UAX #15: heading-26/1/item-3/2; 1.2/prose-12; heading-18/table-1; heading-22/prose-1/1, 2, table-1; Unicode Standard: 3.11.7/prose-2, prose-4] -/
theorem basic_examples :
    -- A D with a dot above, as one character and as two.
    forms [0x1E0A] = both [0x44, 0x307] [0x1E0A] ∧ forms [0x44, 0x307] = both [0x44, 0x307] [0x1E0A] ∧
    -- With a dot below, which comes first in the canonical order: the D is composed with that one, and nothing has both.
    forms [0x1E0C, 0x307] = both [0x44, 0x323, 0x307] [0x1E0C, 0x307] ∧
    forms [0x1E0A, 0x323] = both [0x44, 0x323, 0x307] [0x1E0C, 0x307] ∧
    forms [0x44, 0x307, 0x323] = both [0x44, 0x323, 0x307] [0x1E0C, 0x307] ∧
    -- With a horn between them, which does not block the dot below.
    forms [0x44, 0x307, 0x31B, 0x323] = both [0x44, 0x31B, 0x323, 0x307] [0x1E0C, 0x31B, 0x307] ∧
    -- An E with a macron and a grave accent; with the accent before the macron it is another text, and stays.
    forms [0x1E14] = both [0x45, 0x304, 0x300] [0x1E14] ∧ forms [0x112, 0x300] = both [0x45, 0x304, 0x300] [0x1E14] ∧
    forms [0xC8, 0x304] = both [0x45, 0x300, 0x304] [0xC8, 0x304] ∧
    -- U+212B, the sign of the unit, and the letter that it is equivalent to.
    forms [0x212B] = both [0x41, 0x30A] [0xC5] ∧ forms [0xC5] = both [0x41, 0x30A] [0xC5] := by
  decide +kernel

/-- spec 061 FR2: UAX #15, tables 7 and 8, from l to u: what the canonical forms keep and the compatibility forms don't. [UAX #15: heading-23/prose-1/2, 3, table-1, table-2; explains: heading-23/prose-1/1; Unicode Standard: 3.11.7/prose-3, prose-5] -/
theorem compatibility_examples :
    -- Äffin, with the letters and with the ligature ffi.
    forms [0xC4, 0x66, 0x66, 0x69, 0x6E] = both [0x41, 0x308, 0x66, 0x66, 0x69, 0x6E] [0xC4, 0x66, 0x66, 0x69, 0x6E] ∧
    forms [0xC4, 0xFB03, 0x6E] = [[0x41, 0x308, 0xFB03, 0x6E], [0xC4, 0xFB03, 0x6E], [0x41, 0x308, 0x66, 0x66, 0x69, 0x6E],
      [0xC4, 0x66, 0x66, 0x69, 0x6E]] ∧
    -- IV, as letters and as ROMAN NUMERAL FOUR.
    forms [0x49, 0x56] = both [0x49, 0x56] [0x49, 0x56] ∧ forms [0x2163] = [[0x2163], [0x2163], [0x49, 0x56], [0x49, 0x56]] ∧
    -- GA of Katakana: as one character, and as KA and the voicing mark, each of which has a halfwidth one too.
    forms [0x30AC] = both [0x30AB, 0x3099] [0x30AC] ∧ forms [0x30AB, 0x3099] = both [0x30AB, 0x3099] [0x30AC] ∧
    ([[0xFF76, 0xFF9E], [0x30AB, 0xFF9E], [0xFF76, 0x3099]].all fun text =>
      forms text = [text, text, [0x30AB, 0x3099], [0x30AC]]) = true ∧
    -- A Hangul syllable of three jamo, which the composed forms have as it is.
    forms [0xAC03] = both [0x1100, 0x1161, 0x11AA] [0xAC03] := by
  decide +kernel

/-- spec 061 FR2: chapter 3, §3.12: the syllable U+D4DB, whose mapping is <D4CC, 11B6>, and whose full decomposition takes the
first of these apart too; and a character between two jamo blocks them (D115). -/
theorem hangul_examples :
    reference.mapping? false 0xD4DB = some [0xD4CC, 0x11B6] ∧ forms [0xD4DB] = both [0x1111, 0x1171, 0x11B6] [0xD4DB] ∧
    forms [0xD4CC, 0x11B6] = both [0x1111, 0x1171, 0x11B6] [0xD4DB] ∧
    forms [0x1100, 0x1161, 0x11A8] = both [0x1100, 0x1161, 0x11A8] [0xAC01] ∧
    forms [0x1100, 0x300, 0x1161] = both [0x1100, 0x300, 0x1161] [0x1100, 0x300, 0x1161] := by
  decide +kernel

/-- spec 061 FR2: UAX #15, table 2: texts that are in a form and are not when one follows the other, and what `concatenate` makes
of them. [UAX #15: 1.4/requirement-1/1 to 3, table-1; explains: 1.4/requirement-1/4] -/
theorem concatenation_examples :
    ([(Form.nfd, [0x61, 0x302], [0x323], [0x61, 0x323, 0x302]), (.nfc, [0x61], [0x302], [0xE2]),
        (.nfc, [0x1100], [0x1161, 0x11A8], [0xAC01])].all fun (form, a, b, right) =>
      reference.isNormalized form a && reference.isNormalized form b && !reference.isNormalized form (a ++ b) &&
        reference.concatenate form a b = right) = true ∧
    -- Before U+0062 and after U+0063 nothing changes, and only what is between them is normalized.
    reference.concatenate .nfc [0x1E0A, 0x62, 0x61] [0x302, 0x63, 0x1E0A] = [0x1E0A, 0x62, 0xE2, 0x63, 0x1E0A] := by
  decide +kernel

/-- spec 061 FR2: UAX #15 §12.1: a character that a version does not have ends the process there with an error, and in the next
one it does not. A private-use character is not unassigned. [UAX #15: 4/requirement-6/2] -/
theorem stabilized_examples :
    v17_0_0.stabilized? .nfc [0x44, 0x307, 0x18E00] = none ∧
    v18_0_0.stabilized? .nfc [0x44, 0x307, 0x18E00] = some [0x1E0A, 0x18E00] ∧
    reference.stabilized? .nfc [0xE000] = some [0xE000] := by
  decide +kernel

/-- spec 061 FR2: UAX15-D4, step by step: after 30 non-starters a joiner; before two at once when there are 29; and a starter
begins anew. -/
theorem stream_safe_examples :
    reference.streamSafe (0x61 :: .replicate 30 0x301) = 0x61 :: .replicate 30 0x301 ∧
    reference.streamSafe (0x61 :: .replicate 61 0x301) =
      0x61 :: (.replicate 30 0x301 ++ 0x34F :: (.replicate 30 0x301 ++ [0x34F, 0x301])) ∧
    -- U+0344 is two non-starters, and U+0F73 is a starter that is decomposed to two.
    reference.streamSafe (.replicate 29 0x301 ++ [0x344]) = .replicate 29 0x301 ++ [0x34F, 0x344] ∧
    reference.streamSafe (.replicate 28 0x301 ++ [0xF73, 0x301]) = .replicate 28 0x301 ++ [0xF73, 0x34F, 0x301] ∧
    -- U+1E69 ends in two of them.
    reference.streamSafe (.replicate 30 0x301 ++ 0x1E69 :: .replicate 29 0x301) =
      .replicate 30 0x301 ++ 0x1E69 :: (.replicate 28 0x301 ++ [0x34F, 0x301]) ∧
    reference.streamSafe [] = [] := by
  decide +kernel

/-- spec 061 FR2: UAX #15 §9: the three answers of the quick check, and the order of marks, which gives `No` for characters that
are `Yes`. [UAX #15: 9/requirement-1/4] -/
theorem quick_check_examples :
    [[0xC5], [0x41, 0x30A], [0x212B], [0x71, 0x323, 0x307], [0x71, 0x307, 0x323]].map (reference.quickCheck .nfc) =
      [.Yes, .Maybe, .No, .Maybe, .No] ∧
    [[0xC5], [0x41, 0x30A], [0x71, 0x323, 0x307], [0x71, 0x307, 0x323]].map (reference.quickCheck .nfd) = [.No, .Yes, .Yes, .No] ∧
    (reference.quickCheck .nfkc [0xFB03], reference.quickCheck .nfc [0xFB03]) = (.No, .Yes) := by
  decide +kernel

/-- spec 061 FR2: chapter 3, R5: toNFKC_Casefold folds, removes and composes. -/
theorem nfkc_casefold_examples :
    reference.toNfkcCasefold [0xC4, 0xAD, 0xFB03] = [0xE4, 0x66, 0x66, 0x69] ∧
    reference.toNfkcCasefold [0x41, 0xAD, 0x30A] = [0xE5] := by
  decide +kernel

/-! ## What the statements refuse -/

/-- Normalization with another ordering or composition. -/
def normalizeWith (order compose : List Nat → List Nat) (form : Form) (text : List Nat) : List Nat :=
  let text := order (text.flatMap (reference.decompose form.isCompatible))
  if form.isComposed then compose text else text

/-- An ordering that goes through a text once, with one mark in its hand: each of the others goes one place at most. -/
def orderOnce : List Nat → List Nat
  | [] => []
  | a :: rest => go a rest
where
  go (a : Nat) : List Nat → List Nat
    | [] => [a]
    | b :: rest => if reference.isReorderable a b then b :: go a rest else a :: go b rest

/-- The composition as it was before Corrigendum #5: a character was blocked by one with the same class, and not by one with a
higher class. -/
def composeAfterOld : (fuel l : Nat) → (between rest : List Nat) → List Nat
  | 0, l, between, rest => l :: (between.reverse ++ rest)
  | _, l, between, [] => l :: between.reverse
  | fuel + 1, l, between, c :: rest =>
    let ccc := reference.canonicalCombiningClass
    match between.any (fun b => reference.isStarter b || ccc b = ccc c), reference.composite? l c with
    | false, some p => composeAfterOld fuel p between rest
    | _, _ => if reference.isStarter c then l :: (between.reverse ++ composeAfterOld fuel c [] rest)
      else composeAfterOld fuel l (c :: between) rest

def composeOld : List Nat → List Nat
  | [] => []
  | c :: rest => if reference.isStarter c then composeAfterOld (rest.length + 1) c [] rest else c :: composeOld rest

/-- spec 061 FR20, spec 005 FR13: `normalize_normalize` refuses a normalization that orders in one go, one that does not order,
one that composes as before Corrigendum #5 (its example <1100, 0300, 1161, 0323>), and NFC with the compatibility mappings. -/
theorem wrong_chains_are_refused :
    let right (f : Form → List Nat → List Nat) (text : List Nat) :=
      f .nfc (f .nfc text) = f .nfc text ∧ f .nfd (f .nfc text) = f .nfd text
    (∀ text ∈ [[0x61, 0x315, 0x300, 0x316, 0x334], [0x61, 0x327, 0x307], [0x1100, 0x300, 0x1161, 0x323], [0x3D3]],
      right reference.normalize text) ∧
    ¬right (normalizeWith orderOnce reference.compose) [0x61, 0x315, 0x300, 0x316, 0x334] ∧
    ¬right (normalizeWith id reference.compose) [0x61, 0x327, 0x307] ∧
    ¬right (normalizeWith reference.order composeOld) [0x1100, 0x300, 0x1161, 0x323] ∧
    ¬right (fun form text => if form = .nfc then reference.normalize .nfkc text else reference.normalize form text) [0x3D3] := by
  decide +kernel

/-- spec 061 FR20, spec 005 FR13: `areEquivalent_iff` refuses a normalization that does not order: the two orders of q with two
dots. And `order_unique` refuses an ordering in one go: another way of exchanging gets further. -/
theorem wrong_orderings_are_refused :
    reference.areEquivalent false [0x71, 0x307, 0x323] [0x71, 0x323, 0x307] = true ∧
    normalizeWith id reference.compose .nfd [0x71, 0x307, 0x323] ≠ normalizeWith id reference.compose .nfd [0x71, 0x323, 0x307] ∧
    reference.order [0x315, 0x300, 0x316, 0x334] = [0x334, 0x316, 0x300, 0x315] ∧
    orderOnce [0x315, 0x300, 0x316, 0x334] ≠ reference.order [0x315, 0x300, 0x316, 0x334] := by
  decide +kernel

/-- spec 061 FR20, spec 005 FR13: `isNormalized_of_quickCheck_yes` refuses a check that does not look at the order, and one that
takes `Maybe` for `Yes`; `isNormalized_of_quickCheck_no` one that takes `Maybe` for `No`. -/
theorem wrong_quick_checks_are_refused :
    let unordered (form : Form) (text : List Nat) :=
      if text.all (reference.quickCheckOf form · = .Yes) then QuickCheck.Yes else .No
    let hopeful (form : Form) (text : List Nat) := if reference.quickCheck form text = .No then QuickCheck.No else .Yes
    let fearful (form : Form) (text : List Nat) := if reference.quickCheck form text = .Yes then QuickCheck.Yes else .No
    (unordered .nfd [0x71, 0x307, 0x323] = .Yes ∧ reference.isNormalized .nfd [0x71, 0x307, 0x323] = false) ∧
    (hopeful .nfc [0x41, 0x30A] = .Yes ∧ reference.isNormalized .nfc [0x41, 0x30A] = false) ∧
    (fearful .nfc [0x71, 0x307] = .No ∧ reference.isNormalized .nfc [0x71, 0x307] = true) := by
  decide +kernel

/-- spec 061 FR2, spec 005 FR13: `concatenate_eq` refuses to put one text after the other as it is, and to normalize only the
first character of the second one with the last one of the first: U+0300 has to go before U+0315. -/
theorem wrong_concatenations_are_refused :
    [0x61] ++ [0x302] ≠ reference.normalize .nfc ([0x61] ++ [0x302]) ∧
    [0x62] ++ reference.normalize .nfc [0x315, 0x300] ++ [0x316] ≠ reference.normalize .nfc ([0x62, 0x315] ++ [0x316, 0x300]) ∧
    reference.concatenate .nfc [0x62, 0x315] [0x316, 0x300] = reference.normalize .nfc ([0x62, 0x315] ++ [0x316, 0x300]) := by
  decide +kernel

/-- spec 061 FR2, spec 005 FR13: `isStreamSafe_streamSafe` refuses a process that leaves a text as it is, and one that counts code
points and not what they are decomposed to; `isStreamSafe_normalize` a test that does not decompose: sixteen of U+0344 are 32
non-starters. -/
theorem wrong_stream_safe_processes_are_refused :
    reference.isStreamSafe (.replicate 31 0x301) = false ∧ reference.isStreamSafe (.replicate 16 0x344) = false ∧
    reference.streamSafe (.replicate 16 0x344) = .replicate 15 0x344 ++ [0x34F, 0x344] ∧
    (let test (text : List Nat) := decide (reference.longestMarks 0 text ≤ 30)
     test (reference.normalize .nfd (.replicate 16 0x344)) ≠ test (.replicate 16 0x344)) := by
  decide +kernel

end Unicode.NormalizationTest
