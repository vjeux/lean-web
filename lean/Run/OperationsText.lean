/-!
# Lines of text in Ahem, for the runs of `Run.Operations`

What SVG 2 asks a “CSS-based text renderer” for (11.5): the characters of a text on their lines. No text's steps lay lines out yet, so this stands in for CSS Text 4, CSS Inline Layout 3, CSS Writing Modes 4 and Unicode's bidirectional
algorithm, as far as the cases go: white space is collapsed and trimmed, lines end at line feeds and between words, and letters are turned around where a style, a control character or a letter of Hebrew says so. The font is Ahem, whose letters
are squares.
-/

namespace Run.Operations

/-- What a character has in Ahem: its advance, and its shape by its left, lower, right and upper edge, in the units of the em. Its ascent is 800 and its descent 200, and every character is a square as large as the em but these few. -/
def glyphOfAhem (c : Char) : Rat × Option (Rat × Rat × Rat × Rat) := match c with
  | ' ' | '\u00A0' | '\u2003' | '\u3000' => (1000, none)
  | 'p' => (1000, some (0, -200, 1000, 0))
  | 'É' => (1000, some (0, 0, 1000, 800))
  | '\u2002' => (500, none)
  | '\u200B' | '\u200C' | '\u200D' | '\uFEFF' => (0, none)
  | _ => (1000, some (0, -200, 1000, 800))

/-- What a line needs to know of the element around a character. -/
structure TextStyle where
  size : Rat
  letterSpacing : Rat
  wordSpacing : Rat
  lineHeight : Rat
  /-- `white-space-collapse`, and whether a line can end at a space. -/
  collapse : String
  wraps : Bool
  /-- How far the alignment point of its glyphs is above that of the `text`. -/
  height : Rat
  /-- The embeddings around it, the outermost first: whether each goes from right to left, and whether it overrides the direction of what is in it. -/
  embeddings : List (Bool × Bool)

/-- A typographic character: the characters that it is made of, as the one who asks knows them, the character of the font that shows it, and its level in the sense of Unicode's algorithm. -/
structure Letter (α : Type) where
  own : List α
  char : Char
  style : TextStyle
  level : Nat := 0

namespace Letter
variable {α : Type}

def isFeed (one : Letter α) : Bool := one.char == '\n' || one.char == '\r'
def isSpace (one : Letter α) : Bool := one.char == ' ' || one.char == '\t' || one.isFeed
def advance (one : Letter α) : Rat := if one.isFeed then 0 else (glyphOfAhem one.char).1 * one.style.size / 1000
/-- With the spacing of letters and words, which stands behind it in the direction of its line. -/
def width (one : Letter α) : Rat := if one.isFeed then 0 else one.advance + one.style.letterSpacing + if one.char == ' ' || one.char == '\u00A0' then one.style.wordSpacing else 0
def collapses (one : Letter α) : Bool := ["collapse", "preserve-breaks"].contains one.style.collapse
def goesLeft (one : Letter α) : Bool := one.level % 2 == 1

end Letter

/-- A letter on its line: where it begins, how far its line is behind the first one, and whether it is the first of its line. -/
structure PlacedLetter (α : Type) where
  letter : Letter α
  along : Rat
  across : Rat
  startsALine : Bool

variable {α : Type}

/-! ### White space (CSS Text 4, §4.3) -/

/-- A line without the white space at its end that goes, its last letter first. -/
def trimmed : List (Letter α) → List (Letter α)
  | last :: more => if last.char == ' ' && last.collapses then more else last :: more
  | [] => []

/-- What stays of the white space of a text, and its lines, which end behind each line feed that is kept. -/
def linesOf (letters : List (Letter α)) : List (List (Letter α)) :=
  let (done, line, _) := letters.foldl (init := (([] : List (List (Letter α))), ([] : List (Letter α)), true)) fun (done, line, isBehindSpace) one =>
    if !one.isSpace then (done, one :: line, false)
    else if one.isFeed && ["preserve", "preserve-breaks", "break-spaces"].contains one.style.collapse then ((one :: trimmed line) :: done, [], true)
    else if one.style.collapse == "discard" then (done, line, isBehindSpace)
    else if one.collapses then (if isBehindSpace then (done, line, true) else (done, { one with char := ' ' } :: line, true))
    else (done, { one with char := if one.style.collapse == "preserve-spaces" then ' ' else one.char } :: line, false)
  ((trimmed line :: done).map List.reverse).reverse

/-- A line as several ones that are at most as long as the area: each begins with a word that doesn't fit behind the one in front of it, and the space between the two goes. -/
def wrapped (limit : Rat) (line : List (Letter α)) : List (List (Letter α)) :=
  let words := line.splitBy fun a b => !(a.char == ' ' && a.style.wraps && b.char != ' ')
  let width (word : List (Letter α)) : Rat := word.foldl (fun sum one => sum + one.width) 0
  let (done, last, _) := words.foldl (init := (([] : List (List (Letter α))), ([] : List (Letter α)), (0 : Rat))) fun (done, line, size) word =>
    if line.isEmpty || size + width (trimmed word.reverse) ≤ limit then (done, line ++ word, size + width word) else ((trimmed line.reverse).reverse :: done, word, width word)
  (last :: done).reverse

/-! ### Directions (UAX #9) -/

/-- The characters that say something of the direction and are not shown, and the soft hyphen, which shows only where a word is broken. -/
def isNotShown (c : Char) : Bool := c == '\u00AD' || c == '\u061C' || c == '\u200E' || c == '\u200F' || ('\u202A' ≤ c && c ≤ '\u202E') || ('\u2066' ≤ c && c ≤ '\u2069')

/-- The level of what is in embeddings, in a paragraph that goes from right to left or not. -/
def levelOf (isLeftward : Bool) (embeddings : List (Bool × Bool)) : Nat :=
  embeddings.foldl (fun level (goesLeft, _) => if (level + 1) % 2 == (if goesLeft then 1 else 0) then level + 1 else level + 2) (if isLeftward then 1 else 0)

/-- Whether a character goes from right to left, or nothing where it goes with its neighbors. -/
def goesLeft? (one : Letter α) : Option Bool :=
  match one.style.embeddings.getLast? with
  | some (goesLeft, true) => some goesLeft
  | _ =>
    let c := one.char
    if ('\u0590' ≤ c && c ≤ '\u08FF') || ('\uFB1D' ≤ c && c ≤ '\uFDFF') || ('\uFE70' ≤ c && c ≤ '\uFEFC') then some true
    else if c.isAlphanum || ('\u00C0' ≤ c && c ≤ '\u02B8') || '\u0370' ≤ c && c ≤ '\u1FFF' || '\u2C00' ≤ c then some false else none

/-- The letters without the characters that only say something of the direction, each with the embeddings that these began. -/
def embedded (letters : List (Letter α)) : List (Letter α) :=
  let (done, _) := letters.foldl (init := (([] : List (Letter α)), ([] : List (Bool × Bool)))) fun (done, open_) one => match one.char with
    | '\u202A' | '\u2066' => (done, open_ ++ [(false, false)])
    | '\u202B' | '\u2067' => (done, open_ ++ [(true, false)])
    | '\u202D' => (done, open_ ++ [(false, true)])
    | '\u202E' => (done, open_ ++ [(true, true)])
    | '\u202C' | '\u2069' => (done, open_.dropLast)
    | c => if isNotShown c then (done, open_) else ({ one with style := { one.style with embeddings := one.style.embeddings ++ open_ } } :: done, open_)
  done.reverse

/-- The level of each letter of a line: letters have that of their direction, what is between two of the same one goes with them, all else with its embedding, and the spaces at the end of the line with the paragraph. -/
def leveled (isLeftward : Bool) (line : List (Letter α)) : List (Letter α) :=
  let strong := line.map goesLeft?
  let before := (strong.foldl (fun (done, last) one => (last :: done, one.or last)) (([] : List (Option Bool)), some isLeftward)).1.reverse
  let behind := (strong.foldr (fun one (done, next) => (next :: done, one.or next)) (([] : List (Option Bool)), some isLeftward)).1
  let atTheEnd := (line.reverse.takeWhile (·.isSpace)).length
  (((line.zip strong).zip (before.zip behind)).zipIdx).map fun (((one, own), (a, b)), i) =>
    let level := levelOf isLeftward one.style.embeddings
    if line.length ≤ i + atTheEnd then { one with level := if isLeftward then 1 else 0 } else
    match own.or (if a == b then a else none) with
    | some goesLeft => { one with level := if level % 2 == (if goesLeft then 1 else 0) then level else level + 1 }
    | none => { one with level }

/-- The letters of a line in the order in which they stand there, from left to right (L2). -/
def reordered {β : Type} (levelOf : β → Nat) (line : List β) : List β :=
  let highest := (line.map levelOf).foldl max 0
  ((List.range highest).map (highest - ·)).foldl (init := line) fun line n =>
    (line.splitBy fun a b => decide (n ≤ levelOf a) == decide (n ≤ levelOf b)).flatMap fun run => if run.head?.any (fun one => n ≤ levelOf one) then run.reverse else run

/-! ### Lines -/

/-- An accent stands with the letter in front of it, and the two are one typographic character. Ahem has a glyph of its own for an E with an acute accent. -/
def clustered (letters : List (Letter α)) : List (Letter α) :=
  (letters.foldl (init := ([] : List (Letter α))) fun done one => match done with
    | last :: more => if '\u0300' ≤ one.char && one.char ≤ '\u036F' && !last.isSpace then { last with own := last.own ++ one.own, char := if last.char == 'E' && one.char == '\u0301' then 'É' else last.char } :: more else one :: done
    | [] => [one]).reverse

/-- How far a line box reaches above and below its baseline for a style (CSS Inline Layout 3, §5.3): the leading is halved. -/
def TextStyle.above (style : TextStyle) : Rat := style.size * 4 / 5 + (style.lineHeight - style.size) / 2
def TextStyle.below (style : TextStyle) : Rat := style.lineHeight - style.above

/-- “Laid out as if it were an absolutely positioned element” (SVG 2, §11.5): the lines of a text whose own style is the first one, each with its letters from left to right. The first baseline is at 0. -/
def laidOut (own : TextStyle) (isLeftward : Bool) (limit : Option Rat) (letters : List (Letter α)) : List (PlacedLetter α) :=
  let lines := (linesOf (clustered (embedded letters))).flatMap fun line => match limit with | some limit => wrapped limit line | none => [line]
  (lines.foldl (init := (([] : List (PlacedLetter α)), (none : Option (Rat × Rat)))) fun (done, last) line =>
    let styles := own :: line.map (·.style)
    let (above, below) := ((styles.map (·.above)).foldl max own.above, (styles.map (·.below)).foldl max own.below)
    let across := match last with | none => 0 | some (baseline, below) => baseline + below + above
    let (placed, _) := (reordered (fun (one, _) => one.level) (leveled isLeftward line).zipIdx).foldl (init := (([] : List (PlacedLetter α)), (0 : Rat))) fun (placed, along) (one, i) =>
      ({ letter := one, along := if one.goesLeft then along + one.width else along, across, startsALine := i == 0 } :: placed, along + one.width)
    (done ++ placed.reverse, some (across, below))).1

end Run.Operations
