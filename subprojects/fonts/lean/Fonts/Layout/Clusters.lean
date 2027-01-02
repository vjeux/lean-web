import Fonts.Layout.Match
import Unicode.Text

/-!
# Which characters a glyph stands for

A program that breaks lines, places carets, selects text and takes it apart again asks each glyph for its characters (spec 064 FR16). OpenType leaves the answer to the client, and the engines of browsers have one of
their own: glyphs that cannot be told apart have one number, that of the first character of theirs. A glyph here knows the first and the last character that it was made from, and which glyphs belong together follows from these and
from where the glyphs stand.
-/

namespace Fonts.Layout

open Unicode

/-- How glyphs tell their characters.
[`ttochap1#text-processing-with-opentype-layout/10`] -/
structure Clusters where
  /-- What a reader sees as one character has one number: a letter with its marks, a flag, a family of emoji. -/
  isByGrapheme : Bool := false
  /-- The numbers go on in one direction along the line. So where glyphs changed their order, or were made of characters with others between them, all of them have one number. -/
  isMonotone : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- Sara Am of Thai and Lao: a vowel sign with a part above the letter before it. -/
def saraAm : List Nat := [0x0E33, 0x0EB3]

/-- Whether a character belongs to the grapheme of the one before it, whatever that is. These are the characters of UAX #29's `Extend`, `SpacingMark` and `ZWJ`, with two differences of HarfBuzz: all marks are among them, and
`U+200C` is not. -/
def goesOn (db : Database) (c : Nat) : Bool :=
  (match db.generalCategory c with | .Mn | .Mc | .Me => true | _ => false) || db.isEmojiModifier c || c = 0x200D || saraAm.contains c || (0xFF9E ≤ c && c ≤ 0xFF9F) || (0xE0020 ≤ c && c ≤ 0xE007F)

/-- For each character of a text the first one of its grapheme. As rules 11 to 13 of UAX #29 have it, an emoji behind `U+200D` goes on, too, and so does every second one of the letters for flags. HarfBuzz has none of the rules
for jamo, line ends, prepended characters and conjuncts. -/
def graphemes (db : Database) (text : Array Nat) : Array Nat := Id.run do
  let mut starts : Array Nat := #[]
  let mut start := 0
  for k in [0 : text.size] do
    let c := text.getD k 0
    let last := text.getD (k - 1) 0
    let isSecond := k > 0 && db.isRegionalIndicator c && db.isRegionalIndicator last && start = k - 1
    if k > 0 && (goesOn db c || last = 0x200D && db.isExtendedPictographic c || isSecond) then starts := starts.push start
    else
      start := k
      starts := starts.push k
  return starts

/-- The parts of a text whose glyphs stand together with no others among them, as the first character of its part for each character: the smallest ones that keep each grapheme whole, if there are any, and the characters of each
glyph. `line` has the first and the last character of each glyph, in the order in which they follow each other in the text. -/
def together (starts : Array Nat) (line : List (Nat × Nat)) : Array Nat := (line.foldl (init := (starts, 0)) step).1
where
  /-- One part of all from the one of `a` to the one of `b`. -/
  join (parts : Array Nat) (a b : Nat) : Array Nat :=
    let start := parts.getD a a
    let last := parts.getD b b
    if start ≥ last then parts else parts.map fun p => if start ≤ p && p ≤ last then start else p
  /-- One more glyph, and the last character that a glyph before it has. One that goes back is together with all between. -/
  step (now : Array Nat × Nat) (glyph : Nat × Nat) : Array Nat × Nat :=
    let (parts, most) := now
    let (first, last) := glyph
    let parts := join parts first last
    let parts := if parts.getD first first < parts.getD most most then join parts first most else parts
    (parts, max most last)

/-- The number of each glyph of a line, which has three places for each: that of the character it stands for, and the first and the last one of all that it was made from. `starts` has the graphemes of the text. Where numbers
need not go on in one direction, a ligature has that of its first glyph. -/
def Clusters.numbers (c : Clusters) (starts : Array Nat) (line : List (Nat × Nat × Nat)) : List Nat :=
  let own := if c.isByGrapheme then starts else Array.range starts.size
  if c.isMonotone then let parts := together own (line.map (·.2)); line.map fun (_, first, _) => parts.getD first first
  else line.map fun (origin, _) => own.getD origin origin

end Fonts.Layout
