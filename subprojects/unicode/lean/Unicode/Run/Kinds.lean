import Protocol.Batch
import Unicode.Casing.Mappings
import Unicode.Combination
import Unicode.Derived
import Unicode.Hangul
import Unicode.Normalization.Equivalence
import Unicode.Normalization.Kinds
import Unicode.Normalization.Stability
import Unicode.Rendering.ArabicMarks
import Unicode.Rendering.Orientation
import Unicode.Rendering.Scripts
import Unicode.Rendering.Widths
import Unicode.Syntax.Identifiers

/-!
# What the runner says of the kinds of characters and of texts (spec 061 FR17)

Chapter 3 of the Unicode Standard and UAX #15 define kinds of characters and of sequences by other properties. The suite `database` asks these of every
code point and of texts, and holds the answers to the Character Database's own files where it has them, and otherwise to what follows from them.
-/

namespace Unicode.Run

open Protocol (Json)
open Unicode.Database (SyllablePart CombiningSequence)

/-- From which code point on a function has which value, `left` code points from `c` on after those in `found`. -/
def runsFrom {α : Type} [DecidableEq α] (f : Nat → α) : (left c : Nat) → (found : Array (Nat × α)) → Array (Nat × α)
  | 0, _, found => found
  | left + 1, c, found =>
    let value := f c
    match found.back? with
    | some (_, last) => if last = value then runsFrom f left (c + 1) found else runsFrom f left (c + 1) (found.push (c, value))
    | none => runsFrom f left (c + 1) (found.push (c, value))

/-- A value for each code point. -/
def runs {α : Type} [DecidableEq α] (f : Nat → α) (show' : α → String) : Json :=
  .obj [("runs", .arr ((runsFrom f codePoints 0 #[]).toList.map fun (c, value) => .arr [.num c, .str (show' value)]))]


/-- The kinds of a code point, as letters in a fixed order: each letter stands for one definition that holds of it. -/
def kindsOf (db : Database) (c : Nat) : String :=
  let all : List (Char × Bool) := [
    ('G', db.isGraphic c), ('B', db.isBase c), ('M', db.isCombining c), ('N', db.isNonspacing c), ('E', db.isEnclosing c),
    ('S', db.isSpacing c), ('J', db.isCombiningPart c), ('L', db.isLeadingJamo c), ('V', db.isVowelJamo c), ('T', db.isTrailingJamo c),
    ('Y', db.isSyllable c), ('A', db.isVariationBase c), ('X', db.isGraphemeExtender c), ('D', db.isDecomposable c),
    ('C', db.isCanonicalDecomposable c), ('K', db.isCompatibilityDecomposable c), ('F', Database.isFixedPosition (db.canonicalCombiningClass c)),
    ('H', (Hangul.decomposition? c).isSome), ('U', db.isSingleton c), ('P', db.isExpanding c), ('R', db.isStarterDecomposition c),
    ('Q', db.isNonStarterDecomposition c),
    -- D10a, one of these seven.
    ('g', db.codePointType c == .graphic), ('f', db.codePointType c == .format), ('c', db.codePointType c == .control), ('p', db.codePointType c == .privateUse), ('s', db.codePointType c == .surrogate),
    ('n', db.codePointType c == .noncharacter), ('r', db.codePointType c == .reserved),
    -- D139 to D143 of a text of this character: which case changes it. The file says the same by the five properties `Changes_When_…` (UAX #44 §5.3/table-1).
    ('l', !db.isLowercaseText [c]), ('u', !db.isUppercaseText [c]), ('t', !db.isTitlecaseText (fun t => [t]) [c]), ('d', !db.isCasefoldedText [c]), ('m', db.isCasedText (fun t => [t]) [c]),
    ('k', db.nfkcCasefold c != [c]),
    -- UAX #44 §5.7.3/requirement-3: whether its decompositions are in canonical order before anything is exchanged.
    ('o', [false, true].all fun isCompatible => let text := db.decompose isCompatible c; db.order text == text)]
  String.ofList (all.filterMap fun (letter, holds) => if holds then some letter else none)

/-- `kinds`: for every code point its letters (`kindsOf`), and `derived`, whether each code point's core properties follow from the others (UAX #44, 5.5). -/
def ofKinds (db : Database) : Json :=
  let runs := runs (kindsOf db) id
  match runs with
  | .obj fields => .obj (fields ++ [("derived", .bool ((List.range codePoints).all fun c => decide (db.core c).AreDerived))])
  | other => other

def ofList (text : List Nat) : Json := .arr (text.map fun (c : Nat) => .num c)

/-- What a text is: its combining sequences by D56 and D56a, for each of its places the base it depends on (D61a), its misplaced variation selectors (D57h),
the length of the syllable block at its beginning (D134), whether it is a grapheme base (D58) and a pair that is not blocked (3.11), how it is cased (D139 to
D145), what the quick check says of each form (UAX #15 §9), its stream-safe text (§13) and whether it is stable (§11), the order of its marks for display (UAX #53), its runs of one script (UAX #24 §5), its orientation in a vertical line as one cluster (UAX #50 §3.2.1), and whether each character is wide in an East Asian
text, in another one, and where nothing is known (UAX #11 §5), whether it is a default identifier and what white space its characters are (UAX #31 §2, §4.1). Of a text of two code points, what kind of variation sequence it is (D57c to D57e). -/
def ofText (db : Database) (text : List Nat) : Json :=
  let sequences (isExtended : Bool) := .arr ((db.combiningSequences text isExtended).map fun (s : CombiningSequence) => ofList [s.start, s.base, s.marks])
  let words := fun (t : List Nat) => [t]
  let quick (form : Form) : String := match db.quickCheck form text with | .Yes => "Y" | .No => "N" | .Maybe => "M"
  .obj [
    ("sequences", sequences false), ("extended", sequences true),
    ("bases", .arr ((List.range text.length).map fun i => match db.baseOf? text i with | some b => .num b | none => .null)),
    ("misplaced", ofList (db.misplacedSelectors text)),
    ("syllable", .num (db.syllableAtStart text)), ("block", .bool (db.isSyllableBlock text)),
    -- D124, D127: whether the text begins with one of the fillers, which stand for a part of a block that isn't there.
    ("fillers", .arr ([Database.choseongFiller, Database.jungseongFiller].map fun f => .bool (text.head? == some f))),
    ("graphemeBase", .bool (db.isGraphemeBaseSequence text)), ("nonBlocked", .bool (db.isNonBlockedPair text)),
    ("cases", .str (String.ofList ([('l', db.isLowercaseText text), ('u', db.isUppercaseText text), ('t', db.isTitlecaseText words text),
      ('f', db.isCasefoldedText text), ('c', db.isCasedText words text)].filterMap fun (l, b) => if b then some l else none))),
    ("quick", .str (String.join ([Form.nfc, .nfd, .nfkc, .nfkd].map quick))),
    ("streamSafe", ofList (db.streamSafe text)),
    -- UAX #15 §11.3, §11.5: the NFC of 3.1, 3.2 and 4.0, and of 3.2 by the words of its specification (table 10).
    ("older", .arr ([((3, 1), false), ((3, 2), false), ((4, 0), false), ((3, 2), true)].map fun (v, byLetter) => ofList (db.normalizeAsIn v .nfc text byLetter))),
    ("stable", match db.stabilized? .nfc text with | some t => ofList t | none => .null),
    ("identifier", .bool (db.isIdentifier text)),
    ("space", .str (String.ofList (text.map fun c => match db.patternSpace? c with | some .endOfLine => 'E' | some .ignorable => 'I' | some .horizontal => 'H' | none => '-'))),
    ("display", ofList (db.arabicMarkOrder text)),
    ("scripts", .arr ((db.scriptRuns text).map fun (script, count) => .arr [.str ((Named.names script).headD ""), .num count])),
    -- UAX #50 §3.1 and §3.2.1: how the text stands in a vertical line as one cluster, and whether it wants another glyph there.
    ("vertical", match db.clusterOrientation? text with | some v => .str ((if v.isUpright then "upright" else "rotated") ++ if v.isTransformed then ", transformed" else "") | none => .null),
    ("wide", .arr ([Database.WidthContext.eastAsian, .other, .unknown].map fun context =>
      .str (String.ofList ((text.zip (text.tail.map some ++ [none])).map fun (c, next) => if db.isWide c context next then 'W' else 'N')))),
    ("variation", match text with
      | [c, s] => .obj [("sequence", .bool (db.isVariationSequence c s)), ("assigned", .bool (db.assignedVariation? c s).isSome)]
      | _ => .null)]

/-- `offsets`: whether each pair of texts with a place in each is canonically equivalent at those places (UAX #15 §10). -/
def ofOffsets (db : Database) (pairs : List (List Nat × Nat × List Nat × Nat)) : Json :=
  .arr (pairs.map fun (x, p, y, q) => .bool (db.areOffsetsEquivalent x p y q))

end Unicode.Run
