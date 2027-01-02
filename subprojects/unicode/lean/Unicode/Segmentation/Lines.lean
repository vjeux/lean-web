import Unicode.Encoding.Forms
import Unicode.Gen.Editions
import Unicode.Rendering.Widths
import Unicode.Segmentation.Clusters
import Unicode.Segmentation.Rules

/-!
# Where a line of a text ends (UAX #14)

`lineBreaks` says it for every place of a text, from its start to its end: with `×` no line ends there, with `÷` one can, and with `!` one has to; and it says which rule decides. The rules are those of a version of the
standard. A `Tailoring` changes classes, rules or both, as §8.2 does in its examples, and can't reach those of §6.1.
-/

namespace Unicode.Segmentation

/-! ## What the rules ask of a character -/

/-- LB1: every character gets a class that the rules behind it know. Six classes stand for others: AI, SG and XX for AL, CJ for NS, and SA for CM where the character is a mark and for AL elsewhere. CB stands in no row of the
table, and the rules know it as it is (LB20). [UAX #14: 6.1/prose-2/1, 2, prose-3, table-1; heading-16/prose-2/3; heading-38/requirement-1/2; heading-38/prose-7; heading-73/requirement-1/5; heading-74/requirement-1/2, 5] -/
def resolve : LineBreak → GeneralCategory → LineBreak
  | .AI, _ | .SG, _ | .XX, _ => .AL
  | .CJ, _ => .NS
  | .SA, .Mn | .SA, .Mc => .CM
  | .SA, _ => .AL
  | own, _ => own

/-- What the rules ask of a character, by the database: its class, and three other properties. [UAX #14: 2/prose-7/1, 2, prose-8, prose-9/1, 2; 6.1/prose-2/1] -/
def traits (db : Database) (c : Nat) : Traits where
  point := c
  lineBreak := resolve (db.lineBreak c) (db.generalCategory c)
  eastAsianWidth := db.eastAsianWidth c
  generalCategory := db.generalCategory c
  isPictographic := db.isExtendedPictographic c

/-! ## Other ways to divide lines (§8) -/

/-- What an implementation has otherwise than the default: what the rules ask of a character, from what they ask by the default, and the rules of §6.2. -/
structure Tailoring where
  classes : Database → Traits → Traits := fun _ own => own
  rules : List Rule → List Rule := id
  /-- Whether no line ends inside of a grapheme cluster. -/
  keepsClusters : Bool := false

/-- The classes whose members §6.1 names. -/
def isFixed (value : LineBreak) : Bool := [.BK, .CM, .CR, .GL, .LF, .NL, .SP, .WJ, .ZW, .ZWJ].contains value

/-- What the rules ask of a character with a tailoring, which changes nothing for the members of ten classes. [UAX #14: 6.1/requirement-1] -/
def Tailoring.traits (tailoring : Tailoring) (db : Database) (c : Nat) : Traits :=
  let own := Segmentation.traits db c
  if isFixed own.lineBreak then own else tailoring.classes db own

/-- A character whose class is another one. -/
def withClass (value : LineBreak) (own : Traits) : Traits := { own with lineBreak := value }

/-- Example 3: Korean that is divided at its spaces alone. Ideographs are letters there, and so are syllables and jamo. Without the tailoring a line ends behind each of them. [UAX #14: 8/requirement-1/1, 3; 8.2/prose-2/1, 2;
explains: 8/requirement-1/2; 8.2/prose-2/3] -/
def koreanBySpaces : Tailoring where
  classes _ own := if [.ID, .H2, .H3, .JL, .JV, .JT].contains own.lineBreak then withClass .AL own else own

/-- Example 4: letters and digits that can be divided anywhere. What LB23, LB25 and LB28 say of a letter behind a letter and of a digit beside another one or beside a letter goes, for AL and NU; Hebrew letters keep what
LB28 says of them. [UAX #14: 8.2/prose-3/1, 2, 3, 4] -/
def lettersAnywhere : Tailoring where
  rules := List.flatMap fun rule =>
    let al : Chars := .lineBreak .AL
    let hl : Chars := .lineBreak .HL
    let nu : Chars := .lineBreak .NU
    match rule.name with
    | "LB23" => [{ rule with left := rule.left.map (only hl), right := rule.right.map (only hl) }]
    | "LB25" => if rule.right = [.one nu] && rule.left.getLast? = some (.one nu) then [{ rule with left := [.one (.or (.lineBreak .SY) (.lineBreak .IS)), .many (.or (.lineBreak .SY) (.lineBreak .IS)), .one nu] }] else [rule]
    | "LB28" => [{ rule with left := [.one hl] }, { rule with left := [.one al], right := [.one hl] }]
    | _ => [rule]
where
  /-- `(AL | HL)` without AL. -/
  only (hl : Chars) : Part → Part
    | .one (.or _ _) => .one hl
    | part => part

/-- Example 5: small Kana that can begin a line, as CSS's `normal` has them; by the default they can't, as by its `strict`. [UAX #14: 8/requirement-1/4; 8.2/prose-4/1 to 4; heading-38/requirement-1/2; heading-38/prose-7] -/
def smallKana : Tailoring where
  classes db own := if db.lineBreak own.point = .CJ then withClass .ID own else own

/-- An East Asian text, or any other one whose surroundings are known: of the ambiguous characters, AI, those that are wide there are like ideographs, and the others like letters. What has no ambiguous width goes with them.
[UAX #14: heading-16/prose-2/1, 2; heading-16/prose-7/1, 2, 4; explains: heading-16/prose-7/3] -/
def inContext (context : Database.WidthContext) : Tailoring where
  classes db own := if db.lineBreak own.point = .AI && (db.isWide own.point context || db.eastAsianWidth own.point != .A && context == .eastAsian) then withClass .ID own else own

/-- Example 6: grapheme clusters that stay whole. The rules of §6.1 are asked first, of each character, and those of §6.2 see only the first character of a cluster, so that its class is that of all. [UAX #14: 8.2/prose-5/1 to 3] -/
def wholeClusters : Tailoring where
  keepsClusters := true

/-- The scripts that have orthographic syllables by LB28a. -/
def brahmicScripts : List Script := [.Balinese, .Batak, .Brahmi, .Cham, .Dives_Akuru, .Grantha, .Gurung_Khema, .Javanese, .Kawi, .Makasar, .Tulu_Tigalari]

/-- Example 8: Brahmic scripts that are written with spaces. Their letters are like those of other scripts, those with BA among them; what ends a syllable is a mark, digits are digits, and what has ID otherwise, which are signs of
punctuation, is a letter. [UAX #14: 8.2/requirement-2/1 to 5] -/
def brahmicWords : Tailoring where
  classes db own :=
    let letterOrDigit := withClass (if own.generalCategory = .Nd then .NU else .AL) own
    let isBrahmic := (db.scriptExtensions own.point).any brahmicScripts.contains
    match own.lineBreak with
    | .VI | .VF => withClass .CM own
    | .AK | .AP | .AS => letterOrDigit
    | .BA => if [.Lo, .Lm].contains own.generalCategory && isBrahmic then letterOrDigit else own
    | .ID => if [.Nd, .Po].contains own.generalCategory && isBrahmic then letterOrDigit else own
    | _ => own

/-! ## Where a line ends -/

/-- For each character of a text whether it stands inside of a grapheme cluster, behind the first one of it. `before` has what stands in front of the text, the last character first, and `done` what is known, in the same order. -/
def insideClusters (db : Database) : (done : List Bool) → (before text : List Nat) → List Bool
  | done, _, [] => done.reverse
  | done, before, c :: text => insideClusters db ((!isBoundary db before c) :: done) (c :: before) text

/-- What the rules ask of the characters of a text, where somebody else has given some of them a class: an object that stands for U+FFFC by what it says of itself, or a dictionary that knows where a word of Thai begins. The class of a
character that §6.1 names stays. [UAX #14: heading-37/prose-2/2, 3; heading-73/requirement-1/1, 3, 4; 6.2/requirement-2/1; explains: heading-73/requirement-1/2] -/
def withClasses (others : List (Option LineBreak)) (text : List Traits) : List Traits :=
  text.zipIdx.map fun (own, i) => match others[i]?.join with
    | some value => if isFixed own.lineBreak then own else withClass value own
    | none => own

/-- What decides at every place of a text, from its start to its end: of `n` characters `n + 1`. An empty text has one place, where nothing can end. `others` has the classes that somebody else has for some of the characters.
What hyphenates a text puts U+00AD into it where a word can be divided, and nothing else. [UAX #14: 2/prose-3/1, 2; 2/prose-20/2; 6.1/prose-5/1, 2; 6.1/prose-38; explains: 2/prose-20/1, 3] -/
def lineBreaks (db : Database) (text : List Nat) (tailoring : Tailoring := {}) (others : List (Option LineBreak) := []) : List (Option Decision) :=
  let rules := { db.lineRules with others := tailoring.rules db.lineRules.others }
  let letter := Segmentation.traits db rules.ignore.takenFor
  let isInside := if tailoring.keepsClusters then insideClusters db [] [] text else text.map fun _ => false
  let own := text.map (tailoring.traits db)
  rules.decisions letter ((if others.isEmpty then own else withClasses others own).zip isInside)

/-- Whether a line can end, or has to. [UAX #14: 2/prose-4/1, 2] -/
def isOpportunity : Option Decision → Bool
  | some ⟨_, .no⟩ | none => false
  | some _ => true

/-- Whether a line has to end. [UAX #14: 2/requirement-2/1, 2; 2/prose-11] -/
def isMandatory : Option Decision → Bool
  | some ⟨_, .mandatory⟩ => true
  | _ => false

/-! ## Numbers (§6.2) -/

/-- What stands in front of the first digit of a number: PR or PO, then OP or HY, and then IS, each once at most. [UAX #14: 6.2/prose-67/1 to 3] -/
def numberPrefix : (classes : List LineBreak) → List LineBreak :=
  let skip (some : List LineBreak) : List LineBreak → List LineBreak
    | own :: classes => if some.contains own then classes else own :: classes
    | [] => []
  skip [.IS] ∘ skip [.OP, .HY] ∘ skip [.PR, .PO]

/-- Whether some classes are a number, which should not be divided: a digit behind such a prefix, then digits, SY and IS, and CL or CP and PR or PO at the end, each once at most. [UAX #14: 6.2/requirement-3; 6.2/prose-67/1 to 5] -/
def isNumber (classes : List LineBreak) : Bool := match numberPrefix classes with
  | .NU :: classes => match classes.dropWhile [.NU, .SY, .IS].contains with
    | [] | [.PR] | [.PO] | [.CL] | [.CP] | [.CL, .PR] | [.CL, .PO] | [.CP, .PR] | [.CP, .PO] => true
    | _ => false
  | _ => false

/-! ## Two characters beside each other (§2) -/

/-- What two classes say of a line that ends between them: it can, where they stand beside each other (LD8); only where spaces stand between them (LD9); or not even there (LD10). [UAX #14: 2/prose-12/1, 2, prose-14/1, 2, prose-17/1, 2] -/
inductive Pair where
  | direct
  | indirect
  | prohibited
deriving Repr, DecidableEq

/-- Two characters with nothing between them, and with a space: where a line can end at the first place it is a direct break, and elsewhere the second one decides. [UAX #14: 2/prose-12/1, 2, prose-13/1, prose-13/2, prose-14/1, 2, prose-15/1,
prose-15/2, prose-16, prose-17/1, 2, prose-18] -/
def pair (db : Database) (c d : Nat) : Pair :=
  if isOpportunity ((lineBreaks db [c, d])[1]?.getD none) then .direct
  else if isOpportunity ((lineBreaks db [c, 0x20, d])[2]?.getD none) then .indirect
  else .prohibited

/-! ## Lines of a text (§3) -/

/-- The pieces of a text between which a line can end, each with its characters, and whether the line has to end behind it. `done` has the characters since the last such place, the last one first. -/
def piecesAfter : (done : List Nat) → (text : List Nat) → (behind : List (Option Decision)) → List (List Nat × Bool)
  | done, [], _ => if done.isEmpty then [] else [(done.reverse, true)]
  | done, c :: text, own :: behind => match isOpportunity own with
    | true => ((c :: done).reverse, isMandatory own) :: piecesAfter [] text behind
    | false => piecesAfter (c :: done) text behind
  | done, text, [] => if done.isEmpty && text.isEmpty then [] else [(done.reverse ++ text, true)]

/-- The pieces of a text between which a line can end. -/
def linePieces (db : Database) (text : List Nat) (tailoring : Tailoring := {}) : List (List Nat × Bool) := piecesAfter [] text (lineBreaks db text tailoring).tail

/-- What a line is measured by: a version of the database, how wide each character is, how much room a line has, and whether a piece that is wider than that is divided anywhere. -/
structure Measure where
  db : Database
  width : Nat → Nat := fun _ => 1
  room : Nat
  isEmergency : Bool := false

/-- How wide some characters are without the spaces at their end and what ends the line, which nobody measures. [UAX #14: heading-75/prose-2/2, 4] -/
def Measure.of (m : Measure) (line : List Nat) : Nat := ((line.reverse.dropWhile fun c => [.SP, .BK, .CR, .LF, .NL].contains (m.db.lineBreak c)).map m.width).sum

/-- A line that is too wide, in full ones, each with one character at least, and what is left. `line` has what stands on the one that is filled, the last character first. [UAX #14: 6.1/prose-10/2, 3] -/
def Measure.divide (m : Measure) : (line : List Nat) → (text : List Nat) → List (List Nat) × List Nat
  | line, [] => ([], line.reverse)
  | line, c :: text =>
    if line.isEmpty || m.of (c :: line).reverse ≤ m.room then m.divide (c :: line) text
    else let (all, last) := m.divide [c] text; (line.reverse :: all, last)

/-- Pieces on lines, as many on each as there is room for. A piece that is wider than that stands on a line of its own. [UAX #14: 2/prose-6/1, 2; 6.1/prose-10/1] -/
def Measure.linesOf (m : Measure) : (line : List Nat) → (pieces : List (List Nat × Bool)) → List (List Nat)
  | line, [] => if line.isEmpty then [] else [line]
  | line, (piece, hasToEnd) :: pieces =>
    let (ended, line) := if line.isEmpty || m.of (line ++ piece) ≤ m.room then ([], line ++ piece) else ([line], piece)
    let (divided, line) := if m.isEmergency then m.divide [] line else ([], line)
    ended ++ divided ++ if hasToEnd then line :: m.linesOf [] pieces else m.linesOf line pieces

/-- The lines of a text. -/
def Measure.lines (m : Measure) (text : List Nat) : List (List Nat) := m.linesOf [] (linePieces m.db text)

/-! ## A text in code units -/

/-- The characters of a text in UTF-16, before anything has a class: two surrogates that are a pair are one, and any other one stands for itself, with the class SG. [UAX #14: heading-74/requirement-1/3, 4] -/
def characters16 : (units : List Nat) → List Nat
  | high :: low :: units => match isSurrogatePair high low with
    | true => EncodingForm.utf16.decode [high, low] ++ characters16 units
    | false => high :: characters16 (low :: units)
  | units => units

end Unicode.Segmentation
