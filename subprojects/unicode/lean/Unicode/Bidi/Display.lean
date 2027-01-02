import Unicode.Bidi.Resolve

/-!
# The order in which a text is seen (UAX #9 §3.4, §3.5, §4)

`levelsOf` gives the level of each character of a text, `lineLevels` what white space gets at the end of a line (L1), and `reorder` the places of a line from left to right (L2), with marks behind their letters for whoever wants that (L3).
Which glyphs are mirrored is `isMirrored` (L4). What a higher-level protocol may change (HL1 to HL6) is a `Protocol`.
-/

namespace Unicode.Bidi

/-! ## Higher-level protocols (§4.3) -/

/-- The direction of a paragraph: one that somebody gives (HL1), or by its first strong character, with a default for a paragraph without one. [UAX #9: 3.3.1/requirement-1; 4.3/prose-2/1 to 3; 4.3/requirement-1/1, 4; 4.3/requirement-2;
explains: 4.3/requirement-1/2, 3] -/
inductive Base where
  | is (direction : Direction)
  | auto (default : Direction := .left)
deriving Repr, DecidableEq, Inhabited

/-- What a span of a text can do as if formatting characters stood around it: the isolates end with a PDI, and the others with a PDF. -/
inductive Format where
  | lre | rle | lro | rlo | lri | rli | fsi
deriving Repr, DecidableEq

/-- The type of the character that begins such a span. -/
def Format.first : Format → BidiClass
  | .lre => .LRE | .rle => .RLE | .lro => .LRO | .rlo => .RLO | .lri => .LRI | .rli => .RLI | .fsi => .FSI

/-- The type of the one that ends it. -/
def Format.last : Format → BidiClass
  | .lri | .rli | .fsi => .PDI
  | _ => .PDF

/-- A part of a text with markup or a style sheet: a character with its type, or the place where a span with a format begins or ends, as if the formatting character stood there (HL3). Nobody sees these, and they get no level.
[UAX #9: 4.3/prose-4/1, 2; 4.3/requirement-5/1, 2; explains: 4.3/requirement-5/3] -/
inductive Piece where
  | character (point : Nat) (type : BidiClass)
  | first (format : Format)
  | last (format : Format)
deriving Repr, DecidableEq

/-- What the algorithm asks of a part of a text: its character, which no formatting character of a span needs, and its type. -/
def Piece.own : Piece → Nat × BidiClass
  | .character point type => (point, type)
  | .first format => (0, format.first)
  | .last format => (0, format.last)

/-- Whether a part of a text is a character of it. -/
def Piece.isCharacter : Piece → Bool
  | .character _ _ => true
  | _ => false

/-- What a higher-level protocol has otherwise than the algorithm, and nothing else may be: UAX9-C2. HL3 is in the text, `Piece`; HL4 is for whoever gives each segment by itself; and HL6 is an argument of `isMirrored`.
[UAX #9: 4/prose-2/1 to 3; 4.3/prose-5/1, 2; 4.3/prose-6/1; explains: 4.3/prose-6/2] -/
structure Protocol where
  /-- HL1. -/
  base : Base := .auto
  /-- HL2: EN or AN for every number, without W2. [UAX #9: 4.3/prose-3/1, 2; 4.3/requirement-4/1; explains: 4.3/requirement-4/2] -/
  digits : Option BidiClass := none
  /-- HL5: types of characters that a text has in front of it and behind it, without being there. [UAX #9: 4.3/prose-7/1, 2; 4.3/prose-8/1, 2] -/
  before : Option BidiClass := none
  after : Option BidiClass := none

/-! ## The levels of a text -/

/-- What the algorithm makes of a text: the level of each paragraph, and for each character that of its paragraph and its own, behind I2 and in front of L1; none for one that X9 removes. -/
structure Levels where
  paragraphs : List Nat
  bases : List Nat
  levels : List (Option Nat)
deriving Repr, DecidableEq

/-- The level of a paragraph, and that of each part of it. -/
def paragraphLevels (db : Database) (protocol : Protocol) (text : List Piece) : Nat × List (Option Nat) :=
  let around (type : Option BidiClass) : List (Nat × BidiClass) := type.toList.map ((0, ·))
  -- A character behind the text stands in front of the separator, which ends the paragraph.
  let (own, separator) := match (text.getLast?).map (·.own.2) with
    | some .B => (text.dropLast, text.drop (text.length - 1))
    | _ => (text, [])
  let all := around protocol.before ++ own.map Piece.own ++ around protocol.after ++ separator.map Piece.own
  let level := match protocol.base with
    | .is direction => direction.level
    | .auto default => paragraphLevel (all.map (·.2)) default.level
  let levels := (resolvedLevels db protocol.digits level all).drop (around protocol.before).length
  (level, levels.take own.length ++ levels.drop (own.length + (around protocol.after).length))

/-- The levels of a text, paragraph by paragraph (P1 to I2). [UAX #9: 3.3.1/prose-1/1 to 4; 3/requirement-1/1, 2; 4/requirement-3/1 to 3; explains: 3/requirement-1/3] -/
def levelsOf (db : Database) (protocol : Protocol) (text : List Piece) : Levels :=
  let all := (paragraphsFrom (fun c next => endsParagraph c.own (next.map Piece.own)) [] [] text).map fun own => (own, paragraphLevels db protocol own)
  { paragraphs := all.map (·.2.1)
    bases := all.flatMap fun (own, level, _) => (own.filter Piece.isCharacter).map fun _ => level
    levels := all.flatMap fun (own, _, levels) => ((own.zip levels).filter (·.1.isCharacter)).map (·.2) }

/-- The characters of a text with their types. An object that is no character is U+FFFC, whose type is ON. [UAX #9: 3.2/prose-4] -/
def piecesOf (db : Database) (text : List Nat) : List Piece := text.map fun c => .character c (db.bidiClass c)

/-! ## Lines (L1, L2, L3) -/

/-- White space by L1: that and what formats isolates, and what X9 has removed. [UAX #9: 3.4/1] -/
def isTrailing (type : BidiClass) : Bool := type == .WS || isIsolateInitiator type || type == .PDI || isRemoved type

/-- L1: on a line separators get the level of their paragraph, and so does white space in front of one and at the end. It goes by the types that the characters have by themselves. Each has its type, its level and that of its paragraph.
[UAX #9: 3.4/prose-8; 3.4/1] -/
def lineLevels (line : List (BidiClass × Option Nat × Nat)) : List (Option Nat) := scanBack (fun isEnd (type, level, base) =>
  let isSeparator := type == .S || type == .B
  let isEnd := isSeparator || isEnd && isTrailing type
  (if isEnd then level.map fun _ => base else level, isEnd)) true line

/-- The characters at a level or a higher one at the beginning of a list, each part in its own order, and the rest. -/
def reverseRuns (level : Nat) : (done : List (Nat × Nat)) → (run : List (Nat × Nat)) → (line : List (Nat × Nat)) → List (Nat × Nat)
  | done, run, [] => done.reverse ++ run
  | done, run, c :: line => if level ≤ c.2 then reverseRuns level done (c :: run) line else reverseRuns level (c :: (run.reverse ++ done)) [] line

/-- L2: from the highest level to 1, every run of characters at a level or a higher one is reversed. Each character has its place and its level. [UAX #9: 3.4/prose-11/1, 2; 3.4/table-1; 3.4/table-2; 3.4/table-3; 3.4/table-4] -/
def reorderFrom : (level : Nat) → (line : List (Nat × Nat)) → List (Nat × Nat)
  | 0, line => line
  | level + 1, line => reorderFrom level (reverseRuns (level + 1) [] [] line)

/-- The places of a line from left to right, without those that X9 removes. -/
def reorder (levels : List (Option Nat)) : List Nat :=
  let line := levels.zipIdx.filterMap fun (level, i) => level.map (i, ·)
  (reorderFrom ((line.map (·.2)).foldl max 0) line).map (·.1)

/-- L3, for whoever draws marks behind their letter: marks that stand in front of one from left to right, as they do in a text to the left, are put behind it, in the order of the text. `marks` has those that wait, the last one first.
[UAX #9: 3.4/requirement-1/1 to 3; 3/requirement-2/1, 2; explains: 3/requirement-2/3] -/
def marksBehind (isMark isToTheLeft : Nat → Bool) : (marks : List Nat) → (places : List Nat) → List Nat
  | marks, [] => marks.reverse
  | marks, place :: places =>
    if isMark place && isToTheLeft place then marksBehind isMark isToTheLeft (place :: marks) places
    else place :: marks ++ marksBehind isMark isToTheLeft [] places

/-! ## Mirrored glyphs (L4, HL6) -/

/-- L4: whether a character has the mirrored glyph: it goes to the left, and it has the property. HL6 lets some other characters be mirrored, `others`: those that go to the left, or that are written to the left by themselves and go to
the right. [UAX #9: 3.4/prose-18/1, 2; 3.4/prose-20; 3.4/prose-21/1, 2; 7/requirement-1/1, 2; 4.3/prose-9/1, 2; 4.3/prose-10/1, 4; 4.3/prose-11; 4.3/prose-12; explains: 4.3/prose-10/2, 3] -/
def isMirrored (db : Database) (others : Nat → Bool) (point level : Nat) : Bool := match directionOf level with
  | .right => db.isBidiMirrored point || others point
  | .left => others point && [.R, .AL].contains (db.bidiClass point)

/-- What stands in a text where a character is mirrored: the one whose glyph is its mirror, if there is one. -/
def mirrored (db : Database) (point : Nat) : Nat := match db.bidiMirroringGlyph point with
  | some [other] => other
  | _ => point

/-! ## Lines of a text -/

/-- A list in parts with so many elements each, and the rest as the last one. -/
def partsOf {α : Type} : (lengths : List Nat) → (list : List α) → List (List α)
  | [], [] => []
  | [], list => [list]
  | n :: lengths, list => list.take n :: partsOf lengths (list.drop n)

/-- Whether a character only says something of directions and nobody sees it: what formats isolates, and the marks LRM, RLM and ALM. What X9 removes isn't on a line at all. [UAX #9: 3.3.3/requirement-2/3; 2.6/table-1;
explains: 3.3.3/requirement-2/1, 2] -/
def isInvisible (point : Nat) (type : BidiClass) : Bool := isIsolateInitiator type || type == .PDI || [0x200E, 0x200F, 0x61C].contains point

/-- A character of a line as it is seen: its place in the text, and whether its glyph is mirrored. -/
structure Shown where
  place : Nat
  point : Nat
  isMirrored : Bool
deriving Repr, DecidableEq

/-- The places of a line from left to right, by L1 and L2. Each character has its type, its level and that of its paragraph. [UAX #9: 3.4/prose-11/1, 2; 3.4/1] -/
def orderOf (line : List (BidiClass × Option Nat × Nat)) : List Nat := reorder (lineLevels line)

/-- The lines of a text by how many characters each has, as they are seen: L1 to L4. Without lengths all of it is on one line. `marksAreBehind` is L3, and `others` HL6. [UAX #9: 3.4/prose-11/1, 2; 4/requirement-3/1 to 3; 3.4/1] -/
def linesOf (db : Database) (protocol : Protocol) (text : List Piece) (lengths : List Nat := []) (marksAreBehind : Bool := false) (others : Nat → Bool := fun _ => false) : List (List Shown) :=
  let all := levelsOf db protocol text
  let rows := (((text.filter Piece.isCharacter).map Piece.own).zip (all.levels.zip all.bases)).zipIdx
  (partsOf lengths rows).map fun line =>
    let own := lineLevels (line.map fun (((_, type), level, base), _) => (type, level, base))
    let cells := (line.zip own).toArray
    let isMark (i : Nat) : Bool := (cells[i]?).any fun ((((_, type), _), _), _) => type == .NSM
    let isToTheLeft (i : Nat) : Bool := (cells[i]?).any fun (_, level) => level.any (directionOf · == .right)
    let places := reorder own
    (if marksAreBehind then marksBehind isMark isToTheLeft [] places else places).filterMap fun i => cells[i]?.bind fun ((((c, type), _), place), level) =>
      if isInvisible c type then none else some { place, point := c, isMirrored := isMirrored db others c (level.getD 0) }

/-! ## Letters that join (§3.5) -/

/-- The form of a letter that joins others. -/
inductive JoinedForm where
  | isolated | initial | medial | final
deriving Repr, DecidableEq

/-- Whether a character joins the one on its left, and the one on its right. -/
def joinsLeft (type : JoiningType) : Bool := type == .Dual_Joining || type == .Left_Joining || type == .Join_Causing
def joinsRight (type : JoiningType) : Bool := type == .Dual_Joining || type == .Right_Joining || type == .Join_Causing

/-- The forms of the letters of a text. Two letters can join that stand beside each other in the text, in one level run, where every character has the level of its run and not yet that of its line; and which of them is on the right is
said by the direction of the run: in one to the left the first of them, and in one to the right the second. What X9 has removed is looked at for its joining, as U+200C and U+200D are, and parts no run.
[UAX #9: 3.5/prose-1/1, 2, 4; 3.5/table-1; 3.5/table-2; 3.5/prose-2/1; 3.3.3/requirement-1/1; 6.1/requirement-1/1; explains: 3.5/prose-1/3, 5, 6; 3.5/prose-2/2; 3.3.3/requirement-1/2; 6.1/requirement-1/2] -/
def joinedForms (db : Database) (text : List Nat) (levels : List (Option Nat)) : List (Option JoinedForm) :=
  -- A character that X9 has removed is at the level of the one in front of it. Marks are not seen.
  let withLevels := scan (fun last (c, level) => let level := (level : Option Nat).getD last; ((db.joiningType c, level), level)) ((levels.findSome? id).getD 0) (text.zip levels)
  let pass (last : Option (JoiningType × Nat)) (own : JoiningType × Nat) : Option (JoiningType × Nat) × Option (JoiningType × Nat) := (last, if own.1 == .Transparent then last else some own)
  (withLevels.zip ((scan pass none withLevels).zip (scanBack pass none withLevels))).map fun (own, before, after) =>
    let (right, left) := match directionOf own.2 with
      | .right => (before, after)
      | .left => (after, before)
    let joinedOnTheRight := joinsRight own.1 && right.any fun (other : JoiningType × Nat) => other.2 == own.2 && joinsLeft other.1
    let joinedOnTheLeft := joinsLeft own.1 && left.any fun (other : JoiningType × Nat) => other.2 == own.2 && joinsRight other.1
    match own.1 with
    | .Dual_Joining | .Right_Joining | .Left_Joining =>
      some (if joinedOnTheRight && joinedOnTheLeft then .medial else if joinedOnTheRight then .final else if joinedOnTheLeft then .initial else .isolated)
    | _ => none

end Unicode.Bidi
