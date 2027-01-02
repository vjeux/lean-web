import Unicode.Database

/-!
# Normalization forms

The Unicode Standard, chapter 3, §3.6 (characters that combine), §3.7 (decomposition), §3.11 (the forms) and §3.12 (Hangul), and
UAX #15. Both versions that are here have the same definitions; what differs is the data. The names are the standard's, and the
comments say in this project's words what the definitions with these numbers ask for.
-/

namespace Unicode

/-- The four forms (UAX #15 §1.2/table-1). Two texts are equivalent when they have the same form (`areEquivalent_iff`). [UAX #15: 1.2/prose-1/1] -/
inductive Form where
  /-- D118: decomposed by the canonical mappings. -/
  | nfd
  /-- D119: decomposed by the compatibility mappings too. -/
  | nfkd
  /-- D120: the composition of NFD. -/
  | nfc
  /-- D121: the composition of NFKD. -/
  | nfkc
deriving Repr, DecidableEq, Inhabited

/-- Whether a form decomposes by the compatibility mappings too. [UAX #15: 1.2/prose-1/2] -/
def Form.isCompatible : Form → Bool
  | .nfd | .nfc => false
  | .nfkd | .nfkc => true

/-- Whether a form composes what it has decomposed. -/
def Form.isComposed : Form → Bool
  | .nfd | .nfkd => false
  | .nfc | .nfkc => true

/-- Whether a mapping of a type is applied: a canonical one always, and any other one only with the compatibility mappings. [UAX #44: 5.7.3/prose-2/2] -/
def DecompositionType.isApplied (isCompatible : Bool) : DecompositionType → Bool
  | .None => false
  | .Canonical => true
  | _ => isCompatible

namespace Database

variable (db : Database)

/-! ## Decomposition (§3.7) -/

/-- D62, the decomposition mapping of a character, if it has one that is applied. The arithmetic ones of Hangul (§3.12) are
canonical, and those of the Character Database are of either kind. In UAX #15 it is §1.3/requirement-1, the second and the third sentence, and §1.3/prose-2. [UAX #15: 1.3/requirement-1/2, prose-2/2, 3; UAX #44: 5.7.3/prose-1/1, 2, 5; explains: 5.7.3/prose-1/6; Unicode Standard: 3.7/prose-1, prose-2/1 to 3; 3.11.6/prose-2/3] -/
def mapping? (isCompatible : Bool) (c : Nat) : Option (List Nat) := match Hangul.mapping? c with
  | some text => some text
  | none => match db.decompositionMappingTable.sequence Gen.sequences c with
    | none => none
    | some text => match (db.decompositionType c).isApplied isCompatible with
      | true => some text
      | false => none

/-- D64, a full decomposition, UAX #15 §1.3/requirement-1, the fourth sentence: each character by its mapping, and what comes of it again, for as long as there is a mapping.
`depth` is how often a character can be decomposed again; that `depths` is enough is a part of `IsNormalizing`, which
`editions_are_normalizing` says of every version here. -/
def decomposeWith (isCompatible : Bool) : (depth : Nat) → (c : Nat) → List Nat
  | 0, c => [c]
  | depth + 1, c => match db.mapping? isCompatible c with
    | none => [c]
    | some text => text.flatMap (decomposeWith isCompatible depth)

/-- How often a character of these versions can be decomposed. -/
def depths : Nat := 3

/-- The full decomposition of a character by the canonical mappings, or by the compatibility mappings too. [UAX #15: 1.3/requirement-1/4; Unicode Standard: 3.7/prose-6/1, 2] -/
def decompose (isCompatible : Bool) (c : Nat) : List Nat := db.decomposeWith isCompatible depths c

/-! ## Starters and the canonical ordering (§3.11.4, §3.11.5) -/

/-- D107, a starter: its combining class is 0. A code point that is not assigned is one too. [UAX #15: 1.3/prose-3/5, 7; Unicode Standard: 3.11.4/prose-1, prose-3] -/
def isStarter (c : Nat) : Bool := Nat.beq (db.canonicalCombiningClass c) 0

/-- D108, a reorderable pair, `a` right before `b`: neither is a starter, and the class of `a` is the larger one. [UAX #15: 1.3/prose-3/3; Unicode Standard: 3.6.4/prose-30/1; 3.11.5/prose-1; explains: 3.6.4/prose-30/2] -/
def isReorderable (a b : Nat) : Bool :=
  Nat.blt 0 (db.canonicalCombiningClass b) && Nat.blt (db.canonicalCombiningClass b) (db.canonicalCombiningClass a)

/-- A character goes before those that it is reorderable with: this puts it in front of a sequence in canonical order. -/
def insert (a : Nat) : (rest : List Nat) → List Nat
  | [] => [a]
  | b :: rest => match db.isReorderable a b with
    | true => b :: insert a rest
    | false => a :: b :: rest

/-- D109, the Canonical Ordering Algorithm, UAX #15 §1.3/prose-3: reorderable pairs are exchanged for as long as there are any. In which order makes no
difference (`order_unique`); here it is from the last character to the first one. A starter stays where it is (`order_starters`). [UAX #15: 1.3/prose-3/1; explains: 1.3/prose-3/2; Unicode Standard: 3.11.2/prose-12; 3.11.5/prose-2] -/
def order : (text : List Nat) → List Nat
  | [] => []
  | a :: rest => db.insert a (order rest)

/-! ## Composition (§3.11.6) -/

/-- D114, the primary composite that is canonically equivalent to two characters, if there is one: a character whose canonical
mapping they are, and that is no Full Composition Exclusion. Those of Hangul are arithmetic. [UAX #15: 1.3/prose-4/4; 5/prose-1/2] -/
def composite? (l c : Nat) : Option Nat := match Hangul.compose? l c with
  | some s => some s
  | none => match db.composites.find [l, c] with
    | 0 => none
    | p => some p

/-- D115, whether a character is blocked from a starter before it: by another starter between the two, or by a character there
whose combining class is not below its own. `between` is what is between them. [UAX #15: heading-26/1/item-3/1; Unicode Standard: 3.11.6/prose-19/1 to 5] -/
def isBlocked (between : List Nat) (c : Nat) : Bool :=
  between.any fun b => db.isStarter b || Nat.ble (db.canonicalCombiningClass c) (db.canonicalCombiningClass b)

/-- D117, the Canonical Composition Algorithm, from the character after the starter `l` on, one after the other. By R1 `l` is the
last starter before the character, and `between` has what is between the two, the last one first. By R2 a character goes when
it has a primary composite with `l` and is not blocked from it, and the composite takes the place of `l`. [UAX #15: 9.2/requirement-1/3; explains: 9.2/requirement-1/5; Unicode Standard: 3.11.6/prose-24, prose-25] -/
def composeAfter (l : Nat) (between : List Nat) : (rest : List Nat) → List Nat
  | [] => l :: between.reverse
  | c :: rest => match db.isBlocked between c, db.composite? l c with
    | false, some p => composeAfter p between rest
    | _, _ => match db.isStarter c with
      | true => l :: (between.reverse ++ composeAfter c [] rest)
      | false => composeAfter l (c :: between) rest

/-- D117 from the beginning, UAX #15 §1.3/prose-4: what is before the first starter composes with nothing. At the end no pair is left (`noPair_compose`), and the text is canonically equivalent to what it was (`areEquivalent_normalize`). [UAX #15: 1.3/prose-4/3, 4; 5/prose-1/2; explains: 5/prose-1/1, 3, 4; Unicode Standard: 3.11.6/prose-23] -/
def compose : (text : List Nat) → List Nat
  | [] => []
  | c :: rest => match db.isStarter c with
    | true => db.composeAfter c [] rest
    | false => c :: compose rest

/-! ## The forms (§3.11.7) -/

/-- D65 and D68, the decomposition of a text, compatible or canonical: that of each character, and then the canonical ordering. [UAX #15: 1.3/requirement-1/1; UAX #44: 5.7.3/prose-7, prose-8; Unicode Standard: 3.7.1/prose-1; 3.7.2/prose-1; 3.11.7/prose-6] -/
def decomposition (isCompatible : Bool) (text : List Nat) : List Nat := db.order (text.flatMap (db.decompose isCompatible))

/-- The normalization form of a text (D118 to D121; UAX #15 §1.2/table-1), which UAX15-C1 asks for (UAX #15 §4/requirement-1), and UAX15-C3 to be as `NormalizationTest.txt` has it (§4/requirement-3, §4/requirement-4: the suite
`unicode/normalization` holds every line of the file to it). NFC and NFKC differ only in what they decompose (§1.2/prose-15). [UAX #15: 1.2/prose-2/1; 4/requirement-1/2, requirement-3/2, requirement-4/2; explains: 4/requirement-1/1, requirement-3/1, requirement-4/1; UAX #44: 6.1/requirement-1/1 to 3, requirement-3/1, 2; Unicode Standard: 3.2.7/requirement-1, requirement-3, requirement-4; 3.11.3/prose-1/1 to 3; 3.11.7/prose-2, prose-3, prose-4, prose-5, prose-6, prose-7] -/
def normalize (form : Form) (text : List Nat) : List Nat := match form.isComposed with
  | false => db.decomposition form.isCompatible text
  | true => db.compose (db.decomposition form.isCompatible text)

/-- Whether a text is in a form: UAX15-C2, UAX #15 §4/requirement-2: the form does not change it, which is what §4/requirement-7 holds any other way of testing to. [UAX #15: 4/requirement-2/2, requirement-7/2; 9/requirement-1/4; explains: 4/requirement-2/1, requirement-7/1; Unicode Standard: 3.2.7/requirement-2] -/
def isNormalized (form : Form) (text : List Nat) : Bool := db.normalize form text == text

/-- D70 and D67, canonical and compatibility equivalents, the two kinds of UAX #15 §1.1/requirement-1 and §1.1/requirement-2: texts with the same full decomposition of the one kind or the other. [UAX #15: 1.1/requirement-1/1, 2, requirement-2/1; explains: 1.1/requirement-2/2 to 6; Unicode Standard: 3.7.1/prose-10; 3.7.2/prose-5] -/
def areEquivalent (isCompatible : Bool) (a b : List Nat) : Bool :=
  db.decomposition isCompatible a == db.decomposition isCompatible b

/-! ## Checks, and what is built on the forms (UAX #15) -/

/-- The property that says of a character whether it can be in a form (UAX #15 §9/prose-2, §9/requirement-2). A character that the file doesn't list has Yes (§9/prose-6). [UAX #15: 9/requirement-2/1; explains: 9/requirement-2/2, 3; UAX #44: 5.7.5/prose-2/1, 3, 4; explains: 5.7.5/prose-2/2] -/
def quickCheckOf (form : Form) (c : Nat) : QuickCheck := match form with
  | .nfd => db.nfdQuickCheck c
  | .nfkd => db.nfkdQuickCheck c
  | .nfc => db.nfcQuickCheck c
  | .nfkc => db.nfkcQuickCheck c

/-- `quickCheck`, the sample of UAX #15 §9/data-1, after a character with the combining class `last`: one character after the other, as the sample goes, which takes code points above FFFF as one too. -/
def quickCheckAfter (form : Form) : (last : Nat) → (result : QuickCheck) → (text : List Nat) → QuickCheck
  | _, result, [] => result
  | last, result, c :: rest =>
    let own := db.canonicalCombiningClass c
    match Nat.blt own last && Nat.blt 0 own, db.quickCheckOf form c with
    | true, _ | _, .No => .No
    | _, .Maybe => quickCheckAfter form own .Maybe rest
    | _, .Yes => quickCheckAfter form own result rest

/-- The quick check of a text (UAX #15 §9/prose-1, §9/requirement-1). What its three answers are worth, `isNormalized_of_quickCheck_yes` and `isNormalized_of_quickCheck_no` say; after Maybe, `isNormalized` is asked. [UAX #15: 9/prose-1/1, requirement-1/1, 2; explains: 9/prose-1/2] -/
def quickCheck (form : Form) (text : List Nat) : QuickCheck := db.quickCheckAfter form 0 .Yes text

/-- A code point that no normalization to a form changes, and that keeps apart what is before it and after it: a starter with the
value Yes, as UAX #15 §9.1/prose-11 finds one by properties. `normalize_append` says what that gives. -/
def isBoundary (form : Form) (c : Nat) : Bool := db.isStarter c && db.quickCheckOf form c = .Yes

/-- A text, parted before the last one of its code points with a property. Without one, all of it is the second part. -/
def splitLast (p : Nat → Bool) (text : List Nat) : List Nat × List Nat :=
  match text.reverse.dropWhile (!p ·) with
  | [] => ([], text)
  | c :: before => (before.reverse, c :: (text.reverse.takeWhile (!p ·)).reverse)

/-- UAX #15 §9.1/prose-10: two texts that are in a form, one after the other and in that form again: only what is from the last code point with `isStable` of the first text up to the first such one of the second text is normalized again. For which
properties that is right, `concatenateAt_eq` says. [UAX #15: 9.1/prose-10/2; explains: 9.1/prose-10/4] -/
def concatenateAt (form : Form) (isStable : Nat → Bool) (a b : List Nat) : List Nat :=
  let (before, last) := splitLast isStable a
  before ++ (db.normalize form (last ++ b.takeWhile (!isStable ·)) ++ b.dropWhile (!isStable ·))

/-- UAX #15 §1.4/prose-2 and §9.1/prose-11: the same at the code points that the two properties name. [UAX #15: 1.4/prose-2/2; 9.1/prose-11/2, 3; explains: 1.4/prose-2/3] -/
def concatenate (form : Form) (a b : List Nat) : List Nat := db.concatenateAt form (db.isBoundary form) a b

/-- `toNFKC_Casefold(X)` (chapter 3, §3.13.3, R5): the NFC of what the property gives for each character. -/
def toNfkcCasefold (text : List Nat) : List Nat := db.normalize .nfc (text.flatMap db.nfkcCasefold)

/-- The form of a stabilized text (UAX15-C5, UAX #15 §4/requirement-6; §12.1), and none when a code point of the text is not assigned in this
version. [UAX #15: 4/requirement-6/2; explains: 4/requirement-6/1] -/
def stabilized? (form : Form) (text : List Nat) : Option (List Nat) :=
  if text.any fun c => db.generalCategory c = .Cn then none else some (db.normalize form text)

/-- The combining grapheme joiner, U+034F. -/
def graphemeJoiner : Nat := 0x34F

/-- How many characters a text has before its first starter. -/
def initialMarks (s : List Nat) : Nat := (s.takeWhile (!db.isStarter ·)).length

/-- UAX15-D4, step 3.4: how many non-starters are in a row after `s`, when `count` were before it: all of `s` more if it has no
starter, and otherwise those after its last one. -/
def marksAfter (count : Nat) (s : List Nat) : Nat := match s.any db.isStarter with
  | true => db.initialMarks s.reverse
  | false => count + s.length

/-- UAX15-D4, the Stream-Safe Text Process, step 3, for one code point after the other: `count` is how many non-starters are in a
row so far. When those at the beginning of the NFKD of the code point would make more than 30 of them, a joiner goes before it,
and the count begins again. -/
def streamSafeAfter : (count : Nat) → (text : List Nat) → List Nat
  | _, [] => []
  | count, c :: rest =>
    let s := db.normalize .nfkd [c]
    match Nat.blt 30 (count + db.initialMarks s) with
    | true => graphemeJoiner :: c :: streamSafeAfter (db.marksAfter 0 s) rest
    | false => c :: streamSafeAfter (db.marksAfter count s) rest

/-- UAX15-D4, the process that UAX15-C4 asks for (UAX #15 §4/requirement-5): it puts joiners into long rows of non-starters. [UAX #15: 4/requirement-5/2; explains: 4/requirement-5/1] -/
def streamSafe (text : List Nat) : List Nat := db.streamSafeAfter 0 text

/-- The most non-starters in a row. -/
def longestMarks : (now : Nat) → (text : List Nat) → Nat
  | now, [] => now
  | now, c :: rest => match db.isStarter c with
    | true => max now (longestMarks 0 rest)
    | false => longestMarks (now + 1) rest

/-- UAX15-D3, whether a text is in the Stream-Safe Text Format: its NFKD has no more than 30 non-starters in a row. -/
def isStreamSafe (text : List Nat) : Bool := decide (db.longestMarks 0 (db.normalize .nfkd text) ≤ 30)

end Database

end Unicode
