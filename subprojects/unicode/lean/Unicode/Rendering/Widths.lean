import Unicode.Entries
import Unicode.Gen.Editions

/-!
# Narrow and wide characters (UAX #11)

The property East_Asian_Width has six values, and a layout wants one of two widths. `isWide` is how §4 and §5 of the annex get the one from the other, with the context as a parameter that whoever draws knows. Where the property comes from is checked of the data in
`WidthsTest`.
-/

namespace Unicode.Database

variable (db : Database)

/-- What the surroundings say of an ambiguous character (UAX #11 §4.2/prose-1, §5/requirement-1: its language, script, font, source or markup): that the text is an East Asian one, that it is none, or nothing that can be relied on. [UAX #11: 4.2/prose-1/5; 5/requirement-1/1; explains: 4.2/prose-1/6] -/
inductive WidthContext where
  | eastAsian
  | other
  | unknown
deriving Repr, DecidableEq

/-- The widths of U+2018, U+2019, U+201C and U+201D with a variation selector, by `StandardizedVariants.txt`: not fullwidth with U+FE00, and fullwidth with U+FE01 (UAX #11 §4.3/requirement-1). These are all the sequences of the file that say so. [UAX #11: 4.3/requirement-1/1, 2; 5/requirement-2/1 to 3; explains: 5/requirement-2/4] -/
def widthOfVariation? (c selector : Nat) : Option Bool := match [0x2018, 0x2019, 0x201C, 0x201D].contains c, selector with
  | true, 0xFE00 => some false
  | true, 0xFE01 => some true
  | _, _ => none

/-- UAX #11 §3/prose-2, §4/prose-13, §4/prose-14 and §5/requirement-1: whether a character is wide: F and W always, H, Na and N never, and A in an East Asian context. What can't be known is taken for no such context. Whether the next character is a variation selector decides first, when
the two are a sequence that says it (§4.3/requirement-1); whoever knows that the font has no such glyph gives no `next`, for the sentence wants the width that is drawn. [UAX #11: 3/requirement-1/2, 3, prose-2/1, 2; 4/prose-1/3, prose-10/3; 4.2/prose-1/2; 4.3/requirement-1/3, 4; 5/requirement-1/1, 2; explains: 4/prose-1/1, 2; 4.2/prose-1/1, 3, 4] -/
def isWide (c : Nat) (context : WidthContext) (next : Option Nat := none) : Bool :=
  match next.bind (widthOfVariation? c), db.eastAsianWidth c with
  | some isWide, _ => isWide
  | none, .F | none, .W => true
  | none, .H | none, .Na | none, .N => false
  | none, .A => context = .eastAsian

end Unicode.Database
