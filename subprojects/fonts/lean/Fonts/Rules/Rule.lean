import Fonts.Variations.Tuple
import Fonts.Variations.Metrics
import Fonts.Variations.Space
import Fonts.Table.Head
import Fonts.Table.Os2
import Fonts.TrueType.Glyph
import Fonts.Directory
import Fonts.Layout.Glyphs
import Fonts.Gen.Name
import Fonts.Gen.Stat
import Fonts.Gen.Hints
import Fonts.Gen.Kern
import Fonts.Gen.Post
import Fonts.Gen.Cpal
import Fonts.Gen.Meta
import Fonts.Gen.Dsig
import Fonts.Gen.Sbix
import Fonts.Gen.Merg
import Fonts.Gen.MathTable
import Fonts.Gen.Cmap
import Fonts.Gen.Pclt
import Fonts.Gen.Bitmap
import Fonts.Gen.Registry
import Fonts.Gen.Gdef
import Fonts.Gen.Base
import Fonts.Gen.Colr
import Fonts.Cff.Table

/-!
# What a font has to be

Readers take every font that has a meaning. The pages ask more of the ones who make fonts: that records are in order, that fields agree with
each other, that a table comes with another one. Each of these rules is here a question to a font, with the sentence that asks it, so that a
font can be told which ones it breaks.
-/

namespace Fonts.Rules

/-- Whether a rule is one that a font must hold or one that it should. -/
inductive Strength where
  | must | should
deriving DecidableEq, Repr, Inhabited

/-- One rule: the sentence of the specification, and whether a font holds it. `none` says that it is not about this font. -/
structure Rule where
  /-- `page#section/n`, with the number of the sentence there, or `page#section` for what the section says as a whole. -/
  source : String
  strength : Strength := .must
  holds? : Font → Read (Option Bool)

/-- A rule about a table, or a part of one, that a font can be without. -/
def Rule.about {α : Type} (part : Font → Read (Option α)) (source : String) (holds : Font → α → Read Bool) (strength : Strength := .must) : Rule where
  source
  strength
  holds? f := do (← part f).mapM (holds f)

/-- What a font says of a rule: that it holds it, that it breaks it, that it has nothing to do with it, or why that cannot be read. -/
inductive Verdict where
  | holds | broken | none
  | unreadable (why : Fault)
deriving DecidableEq, Repr, Inhabited

def Rule.verdict (r : Rule) (f : Font) : Verdict := match r.holds? f with
  | .ok (some true) => .holds
  | .ok (some false) => .broken
  | .ok none => .none
  | .error why => .unreadable why

/-! ## What the rules ask with -/

/-- Whether each value goes with the next one. -/
def isChain {α : Type} (goes : α → α → Bool) : List α → Bool
  | a :: b :: rest => goes a b && isChain goes (b :: rest)
  | _ => true

def isDistinct {α : Type} [BEq α] : List α → Bool
  | a :: rest => !rest.contains a && isDistinct rest
  | [] => true

def list {α : Type} (a : Elems α) : Read (List α) := return (← a.toArray).toList

def has (f : Font) (tag : String) : Bool := f.tables.any (·.tableTag = .of tag)

/-- A font whose outlines are those of TrueType, or of `CFF ` or `CFF2`. -/
def hasTrueType (f : Font) : Bool := has f "glyf"
def isVariable (f : Font) : Bool := has f "fvar"

/-- Names that a font gives itself have numbers from 256 to 32767.
[`name#name-ids/3`] -/
def isOwnName (id : Nat) : Bool := 255 < id && id < 32768

/-- Pairs of code points for the characters that a tag can have. -/
def isLetterCode (c : Nat) : Bool := (0x41 ≤ c && c ≤ 0x5A) || (0x61 ≤ c && c ≤ 0x7A)
def isDigitCode (c : Nat) : Bool := 0x30 ≤ c && c ≤ 0x39
def isCapitalCode (c : Nat) : Bool := 0x41 ≤ c && c ≤ 0x5A
def codes (tag : Tag) : List Nat := [0x1000000, 0x10000, 0x100, 1].map fun d => tag.code / d % 0x100

/-- A tag for an axis or for metadata: it begins with a letter and has only letters, digits and spaces, and these only at its end. -/
def hasTagCharacters (tag : Tag) : Bool :=
  let own := codes tag
  own.head?.any isLetterCode && own.all fun c => isLetterCode c || isDigitCode c || c = 0x20
def hasSpacesAtEnd (tag : Tag) : Bool := ((codes tag).dropWhile (· ≠ 0x20)).all (· = 0x20)
/-- [`dvaraxisreg#syntactic-requirements-for-design-variation-axis-tags/3,4`] -/
def isNarrowTag (tag : Tag) : Bool := hasTagCharacters tag && hasSpacesAtEnd tag

/-- A tag that somebody made for a font: a capital letter, and then capital letters and digits. -/
def isPrivateTag (tag : Tag) : Bool :=
  let own := (codes tag).filter (· ≠ 0x20)
  own.head?.any isCapitalCode && own.all fun c => isCapitalCode c || isDigitCode c

def fvar? (f : Font) : Read (Option VariationSpace) := f.variationSpace?
def stat? (f : Font) : Read (Option Stat.Header) := return (← f.known? (.of "STAT") Stat.Header.read).map (·.2)
def head? (f : Font) : Read (Option Head) := if has f "head" then some <$> f.head else return none
def variableHead? (f : Font) : Read (Option Head) := if isVariable f then head? f else return none
def trueType? (f : Font) : Read (Option TrueType.Glyphs) := f.glyphs?
def os2? (f : Font) : Read (Option Os2Base) := return (← f.os2?).map (·.base)
def names? (f : Font) : Read (Option Name.NamingTable) := return (← f.known? (.of "name") Name.NamingTable.read).map (·.2)
def cmap? (f : Font) : Read (Option Cmap.Header) := return (← f.known? (.of "cmap") Cmap.Header.read).map (·.2)

/-- The language of a mapping (`cmap#use-of-the-language-field-in-cmap-subtables`), whose place depends on the format. Format 14 has none. -/
def languageOf (r : Cmap.EncodingRecord) : Read Nat := do
  let b ← r.subtableOffset.bytes
  let format ← b.u16 0
  if format = 14 then return 0 else if [8, 10, 12, 13].contains format then b.u32 8 else b.u16 4

/-- The numbers of 16 bits that a string of so many bytes has, or nothing for an odd number of bytes. -/
def units? (p : Place) (length : Nat) : Read (Option (List Nat)) := do
  if length % 2 = 1 then return none
  let b ← p.bytes
  some <$> (List.range (length / 2)).mapM fun k => b.u16 (2 * k)

/-- Whether numbers of 16 bits are UTF-16: each first half of a pair has its second one behind it, and none of these stands alone. -/
def isUtf16 : List Nat → Bool
  | [] => true
  | [a] => !(0xD800 ≤ a && a < 0xE000)
  | a :: b :: rest => if 0xD800 ≤ a && a < 0xDC00 then 0xDC00 ≤ b && b < 0xE000 && isUtf16 rest else !(0xDC00 ≤ a && a < 0xE000) && isUtf16 (b :: rest)

/-- Every glyph that has a description, with its number. -/
def descriptions (g : TrueType.Glyphs) : Read (List (Nat × TrueType.GlyphDescription)) :=
  (List.range g.numGlyphs).filterMapM fun glyph => return (← g.get glyph).map (glyph, ·)

/-- A rule that only asks for a table in some fonts. -/
def needs (source : String) (isAbout : Font → Bool) (tables : List String) (strength : Strength := .must) : Rule where
  source
  strength
  holds? f := return if isAbout f then some (tables.all (has f)) else none

end Fonts.Rules
