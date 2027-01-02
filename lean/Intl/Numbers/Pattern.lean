import Intl.Numbers.Plural

/-!
# Number patterns

The patterns of UTS #35 Part 3 (`#Number_Format_Patterns`): what stands before and behind the number, how its digits are grouped, and which
pattern a negative number has or one with an explicit plus sign.
-/

namespace Intl.Numbers

/-- What a pattern has beside its digits (`#Special_Pattern_Characters`). [Special_Pattern_Characters/table-1] -/
inductive Piece where
  /-- What stands for itself. -/
  | literal (text : String)
  | minus
  | plus
  | percent
  | perMille
  /-- So many `¤`: the symbol, the code, the name, … of the currency. -/
  | currency (signs : Nat)
  /-- The sign of an approximate number, which no pattern of the data has: `#Approximate_Number_Formatting` puts it in. -/
  | approximately
deriving DecidableEq, Repr, Inhabited

/-- A pattern for the numbers of one sign. -/
structure Subpattern where
  before : List Piece
  /-- What stands for the digits: `#,##0.00`. -/
  number : List Char
  after : List Piece
deriving DecidableEq, Repr, Inhabited

/-- A character, and whether it is quoted: then it stands for itself. -/
abbrev PatternChar := Char × Bool

/-- The characters of a pattern without its quotation marks (`#Quoting_Rules`). `isIn` says whether one is open. [Quoting_Rules/requirement-1/1 to 3; Special_Pattern_Characters/requirement-1/1 to 3] -/
def readQuotes (isIn : Bool) : List Char → List PatternChar
  | '\'' :: '\'' :: cs => ('\'', true) :: readQuotes isIn cs
  | '\'' :: cs => readQuotes (!isIn) cs
  | c :: cs => (c, isIn) :: readQuotes isIn cs
  | [] => []

/-- A piece behind the others: letters next to each other are one. -/
def addPiece (p : Piece) : List Piece → List Piece
  | .literal t :: ps => match p with
    | .literal s => .literal (s ++ t) :: ps
    | _ => p :: .literal t :: ps
  | .currency n :: ps => match p with
    | .currency m => .currency (m + n) :: ps
    | _ => p :: .currency n :: ps
  | ps => p :: ps

/-- What stands before a number or behind it. [Special_Pattern_Characters/prose-1/1 to 6; Special_Pattern_Characters/table-1; Special_Pattern_Characters/prose-4/1 to 3; Number_Patterns/requirement-3/1; perMille/prose-1/2, 3; percentSign/prose-1/2, 3] -/
def readPieces : List PatternChar → List Piece
  | [] => []
  | (c, isQuoted) :: cs =>
    let p := if isQuoted then Piece.literal c.toString else match c with
      | '-' => .minus
      | '+' => .plus
      | '%' => .percent
      | '‰' => .perMille
      | '¤' => .currency 1
      | c => .literal c.toString
    addPiece p (readPieces cs)

/-- Is a character one of those that stand for digits? -/
def isOfNumber : PatternChar → Bool
  | (c, isQuoted) => !isQuoted && (c.isDigit || c == '#' || c == '@' || c == ',' || c == '.')

/-- Does a character of a number stand for its decimal separator: a `.`, or the sign for the currency, which can have that place? -/
def isPoint (c : Char) : Bool := c == '.' || c == '¤'

/-- The pattern for one sign: what stands before the number, the number, and what stands behind it. The sign for the currency can be in any of the three; between two digits it is in the place of their separator, as in `0¤00`.
The exponent of a scientific pattern is no part of the number here: `E0` is a literal behind it. [Special_Pattern_Characters/requirement-3/2; Special_Pattern_Characters/requirement-4/1, 2; Special_Pattern_Characters/table-2] -/
def readSubpattern (cs : List PatternChar) : Subpattern :=
  let before := cs.takeWhile fun c => !isOfNumber c
  let rest := cs.dropWhile fun c => !isOfNumber c
  let (number, behind) := (rest.takeWhile isOfNumber, rest.dropWhile isOfNumber)
  let more := behind.dropWhile (· == ('¤', false))
  let fraction := more.takeWhile isOfNumber
  if more.length < behind.length && !fraction.isEmpty && !number.contains ('.', false) then
    { before := readPieces before, number := number.map (·.1) ++ '¤' :: fraction.map (·.1), after := readPieces (more.dropWhile isOfNumber) }
  else { before := readPieces before, number := number.map (·.1), after := readPieces behind }

/-- A pattern: that of positive numbers, and that of negative ones if it says it. -/
structure Pattern where
  positive : Subpattern
  explicitNegative : Option Subpattern
deriving DecidableEq, Repr, Inhabited

/-- [Special_Pattern_Characters/requirement-3/1, 2; Special_Pattern_Characters/prose-2/2, 3; Special_Pattern_Characters/prose-3/1 to 3] -/
def Pattern.read (s : String) : Pattern :=
  let cs := readQuotes false s.toList
  let isEnd (c : PatternChar) : Bool := c == (';', false)
  let positive := readSubpattern (cs.takeWhile fun c => !isEnd c)
  -- "Trailing semicolons are ignored."
  match (cs.dropWhile fun c => !isEnd c).drop 1 with
  | [] => { positive, explicitNegative := none }
  | negative => { positive, explicitNegative := some { readSubpattern negative with number := positive.number } }

/-- The pattern of negative numbers: without an explicit one, the positive one behind a minus sign. [Special_Pattern_Characters/requirement-3/3 to 5; Special_Pattern_Characters/prose-2/1] -/
def Pattern.negative (p : Pattern) : Subpattern := p.explicitNegative.getD { p.positive with before := .minus :: p.positive.before }

/-- A pattern with something else in the place of its minus signs. -/
def Subpattern.instead (p : Subpattern) (others : List Piece) : Subpattern :=
  let replace (ps : List Piece) : List Piece := ps.flatMap fun q => if q == .minus then others else [q]
  { p with before := replace p.before, after := replace p.after }

/-- The negative pattern with something else in the place of its minus signs, and the positive one where it has none, as one with parentheses. [Explicit_Plus/1/item-1/1; Explicit_Plus/1/item-3/1] -/
def Pattern.instead (p : Pattern) (others : List Piece) : Subpattern :=
  let n := p.negative
  if n.before.contains .minus || n.after.contains .minus then n.instead others else p.positive

/-- The pattern with a plus sign that is shown, where the one for negative numbers has its minus sign. [Explicit_Plus/1/intro/1, 2; Explicit_Plus/1/item-2/1; plusSign/prose-1/2 to 4] -/
def Pattern.withPlus (p : Pattern) : Subpattern := p.instead [.plus]

/-- The pattern for an approximate number: the sign for that is in the place of the minus sign, or before the minus or the plus sign that the number has.
[approximatelySign/prose-1/1, 2; Approximate_Number_Formatting/prose-1/1; Approximate_Number_Formatting/prose-2/1; Approximate_Number_Formatting/requirement-1/1 to 3] -/
def Pattern.approximately (p : Pattern) (isNegative hasPlus : Bool) : Subpattern :=
  if isNegative then p.negative.instead [.approximately, .minus] else p.instead (if hasPlus then [.approximately, .plus] else [.approximately])

/-! ## Grouping -/

/-- How the digits of a number are grouped: how many are in the last group, and how many in each group before it. -/
structure Grouping where
  primary : Nat
  secondary : Nat
deriving DecidableEq, Repr, Inhabited

/-- The grouping that a pattern shows, if it has any: the digits behind its last separator are one group, and those between the last two show how many are in every other one. [Special_Pattern_Characters/prose-7/1 to 8; heading-284/requirement-1/1 to 4] -/
def Subpattern.grouping (p : Subpattern) : Option Grouping :=
  match ((String.ofList (p.number.takeWhile (!isPoint ·))).splitOn ",").reverse with
  | last :: before :: more => some { primary := last.length, secondary := if more.isEmpty then last.length else before.length }
  | _ => none

/-- A text in groups from its end: `primary` characters, and then `secondary` ones each time. -/
def groupsBack (size : Nat) : (fuel : Nat) → (reversed : List Nat) → List (List Nat)
  | 0, us => [us]
  | fuel + 1, us => if us.length ≤ size || size == 0 then [us] else us.take size :: groupsBack size fuel (us.drop size)

/-- The groups of an integer, from left to right. There is no separator before fewer than `least` digits (`minimumGroupingDigits`). [Special_Pattern_Characters/prose-7/1, 3; Special_Pattern_Characters/prose-11/1 to 3; Special_Pattern_Characters/prose-12/1, 2; Examples_of_minimumGroupingDigits/table-1] -/
def Grouping.split (g : Grouping) (least : Nat) (integer : List Nat) : List (List Nat) :=
  if integer.length < g.primary + least || g.primary == 0 then [integer]
  else
    let us := integer.reverse
    ((us.take g.primary :: groupsBack g.secondary us.length (us.drop g.primary)).map List.reverse).reverse

end Intl.Numbers
