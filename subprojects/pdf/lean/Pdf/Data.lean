import Pdf.Table

/-!
# What the other tables say (ISO 32000-2)

Beside its tables of entries the standard has tables of operators, of flags, of characters with their codes, and of names and numbers that
mean something. `Pdf.Gen` has a list for each, with rows of these types: `Gen.colorOperators`, `Gen.annotationFlags`. What a row says in a
sentence is in `prose` by its number, as in `Pdf.Table`, and what a sentence says of two rows is in both. A few words that stand in a cell and
in no file have such a number, too, or are what they mean here: `Category.pathPainting`.
-/

namespace Pdf

/-- A name of PDF, or a sign, that the text says something of. -/
structure Named where
  name : String
  /-- What stands in parentheses before it says more: the version that it came with. -/
  needs : List Need := []
  refers : List Reference := []
  prose : List Nat := []
deriving Inhabited

/-- The same for a number: of a style, of a mode, of a type. -/
structure Numbered where
  number : Nat
  needs : List Need := []
  refers : List Reference := []
  prose : List Nat := []
deriving Inhabited

/-- The same for a few words, by the number of these. -/
structure Worded where
  words : Nat
  needs : List Need := []
  refers : List Reference := []
  prose : List Nat := []
deriving Inhabited

/-- Some bits of an integer: the first and the last, counted from 1 for the lowest (12.7.4.1, 0x06f4b40e). -/
structure Flag where
  bits : Nat × Nat
  name : Option String := none
  needs : List Need := []
  refers : List Reference := []
  prose : List Nat := []
deriving Inhabited

/-- Whether one of some flags is set in an integer, by its name in their table. -/
def Flag.isSet (flags : List Flag) (name : String) (bits : Nat) : Bool :=
  (flags.find? (·.name == some name)).any fun flag => bits.testBit (flag.bits.1 - 1)

/-- What stands for a character in a literal string (table 3): `\n`. -/
structure EscapeSequence where
  sequence : String
  /-- What the character is called, by numbers; nothing for `\ddd`, which has its number itself. -/
  name : Option Nat := none
  code : Option Nat := none
  alias : Option Nat := none
  prose : List Nat := []
deriving Inhabited

/-! ## Operators -/

/-- An operator of a content stream (7.8.2). -/
structure Operator extends Named where
  /-- What stands before it, for each of its forms. Where their number is open, a word ends in `…`: `c1…`, `cn`. -/
  operands : List (List String)
deriving Inhabited

/-- An operator as the summary of annex A has it. -/
structure ContentOperator extends Named where
  /-- The operators of PostScript that do the same. -/
  postScript : List String
deriving Inhabited

/-- What some operators have in common (table 50). -/
inductive Category where
  | generalState
  | specialState
  | pathConstruction
  | pathPainting
  | clippingPath
  | textObject
  | textState
  | textPosition
  | textShowing
  | type3Font
  | color
  | shading
  | inlineImage
  | xobject
  | markedContent
  | compatibility
deriving Repr, DecidableEq, Inhabited

/-- The operators of a category (table 50). -/
structure OperatorCategory where
  category : Category
  operators : List String
  refers : List Reference := []
  prose : List Nat := []
deriving Inhabited

/-- An operator of a function of type 4 (annex B): what it takes from the stack and what it leaves there, the top at the end. -/
structure FunctionOperator extends Named where
  operands : List String
  results : List String
deriving Inhabited

/-! ## Characters -/

/-- A character with its code. The glyph is how the text shows it, which for the characters of a font with signs is something like it. -/
structure Character where
  glyph : Option String := none
  name : String
  code : Nat
  prose : List Nat := []
deriving Inhabited

/-- One that says something in a file, with what it is called by the numbers of these words (tables 1 and 2). -/
structure Sign where
  glyph : Option String := none
  code : Nat
  name : Option Nat := none
  alias : Option Nat := none
  prose : List Nat := []
deriving Inhabited

/-- A character of the Latin fonts with its codes in the four encodings (D.2). -/
structure LatinCharacter where
  glyph : Option String := none
  name : String
  standard : Option Nat := none
  macRoman : Option Nat := none
  winAnsi : Option Nat := none
  pdfDoc : Option Nat := none
  /-- The item of the list below the table that is about it. -/
  footnote : Option Nat := none
deriving Inhabited

/-- What a code is in PDFDocEncoding (D.3). What a character is called, and its other name, stand by their numbers. -/
structure PdfDocCharacter where
  code : Nat
  glyph : Option String := none
  unicode : Option Nat := none
  name : Option Nat := none
  alias : Option Nat := none
  /-- `U`: no character has the code. `SR`: XML can need another way to write it. -/
  note : Option String := none
deriving Inhabited

/-- A character that a name in a content set does not have as it is (14.10.3.4): what it is called, by its number, and the bytes that stand for
it. -/
structure WebCaptureEscape where
  character : Nat
  code : Nat
  escape : List UInt8
deriving Inhabited

/-! ## Files -/

structure Filter extends Named where
  hasParameters : Bool
deriving Inhabited

/-- A field of an entry of a cross-reference stream, for each type of entry (table 18). -/
structure StreamField extends Numbered where
  kind : Nat
deriving Inhabited

/-- How many bits an item of a hint table has: so many, or as many as an item of another table says (F.4). -/
inductive HintSize where
  | bits (count : Nat)
  | item (table : String) (number : Nat)
deriving DecidableEq, Repr, Inhabited

structure HintItem extends Numbered where
  size : HintSize
  /-- Whether all that come behind it are like it. -/
  isRepeated : Bool := false
deriving Inhabited

/-! ## Color and images -/

/-- A parameter of the graphics state (8.4.1). -/
structure Parameter extends Worded where
  kinds : List Kind
deriving Inhabited

/-- A color space with the family that it is of: the number of what stands above it in table 61. -/
structure ColorSpaceFamily extends Named where
  family : Nat
deriving Inhabited

/-- What a field of an ICC profile's header can be: the names that ICC gives the values, by their numbers, and their four letters. -/
structure IccField where
  name : String
  values : List (Nat × String)
deriving Inhabited

/-- An array for each color space; none where only a sentence says which one. -/
structure Ranges extends Named where
  array : Option Object := none
deriving Inhabited

/-- What comes behind a flag in the stream of a mesh of patches (8.7.4.5.8). -/
structure PatchData where
  flag : Nat
  data : List String
  refers : List Reference := []
  prose : List Nat := []
deriving Inhabited

/-- A short form in an inline image (8.9.7). -/
structure Abbreviation where
  name : String
  short : Option String := none
  needs : List Need := []
  prose : List Nat := []
deriving Inhabited

/-- What a program of a spot function computes of its two numbers, as the operators of annex B with what each of them takes. -/
inductive Formula where
  | x
  | y
  | number (value : Rat)
  | one (operator : String) (a : Formula)
  | two (operator : String) (a b : Formula)
  /-- The first one where the condition is true, and the second one where it is not. -/
  | choice (condition first second : Formula)
deriving Repr, DecidableEq, Inhabited

/-- A function with a name (10.6.3), or the place in its program of a word that is no operator. -/
structure SpotFunction extends Named where
  formula : Except Nat Formula
deriving Inhabited

/-! ## Fonts -/

/-- A type of fonts with what it is one of: the number of these words. -/
structure FontType extends Named where
  kind : Nat
deriving Inhabited

structure CMapName extends Named where
  /-- Whose characters it is for: the number of the heading above it. -/
  characters : Nat
deriving Inhabited

structure CharacterCollection where
  names : List String
  classes : List String
  prose : List Nat := []
deriving Inhabited

structure FontProgram extends Named where
  subtype : Option String := none
deriving Inhabited

/-! ## Interaction -/

/-- `[page /XYZ left top zoom]` (12.3.2.2). -/
structure Destination extends Named where
  parameters : List String
deriving Inhabited

structure AnnotationType extends Named where
  isMarkup : Bool
deriving Inhabited

structure AnnotationState extends Named where
  model : String
deriving Inhabited

/-- A light on a 3D model: its red, green and blue, and where it shines to, or nothing for one from all sides. -/
structure Light where
  color : List Rat
  direction : Option (List Rat) := none
deriving Repr, DecidableEq, Inhabited

/-- Lights by a name (13.6.4.5). -/
structure LightingScheme extends Named where
  lights : List Light := []
deriving Inhabited

/-- What a node of a 3D model is, in the two kinds of annotations that show one: the sentences. -/
structure Node3DSubtype extends Named where
  annotation : List Nat
  richMedia : List Nat
deriving Inhabited

/-- A parameter behind the `#` of a URL (annex O). -/
structure FragmentParameter extends Named where
  arguments : List String
deriving Inhabited

/-! ## The structure of a document -/

/-- How an element of a standard type stands in a document (tables 364 to 375, second column). -/
inductive StandardLevel where
  | document
  | grouping
  | block
  | inline
  /-- Only in one of this type. -/
  | inside (type : String)
deriving Repr, DecidableEq, Inhabited

structure StructureType extends Named where
  /-- One or several, of which the elements around it decide (14.8.4.1, 0x3704476f). -/
  levels : List StandardLevel
deriving Inhabited

/-- Which elements a layout attribute is for (table 377). -/
inductive Owners where
  | any
  | grouping
  | block
  /-- Blocks with text. -/
  | blockWithText
  /-- Blocks that have something of a line in them. -/
  | blockWithInline
  /-- Blocks with content, at any depth. -/
  | blockWithContent
  | inline
  /-- What stands in a line, but with `Placement` other than `Inline`. -/
  | inlinePlaced
  /-- All with text whose lines go down or up. -/
  | withVerticalText
  | type (name : String)
deriving Repr, DecidableEq, Inhabited

structure LayoutAttribute extends Named where
  elements : List Owners
  isInheritable : Bool
deriving Inhabited

/-- How often an element can be in another one (table L.1, which has `1..n` too, and no relation is that). -/
inductive Occurrence where
  /-- `∅*`: only where the outer one groups others (0x256e217e). An element that has no relation to another can't be in it: `∅`
  (0xc4ef3cf3). -/
  | whereGrouping
  /-- `0..n` (0x7c1cd935) -/
  | any
  /-- `0..1` -/
  | atMostOnce
  /-- `1`; the text says `1..n` as well (0x3374e119), and no two elements are related so. -/
  | once
  /-- `‡`: the text about the element says it. -/
  | asDescribed
  /-- `[a]`: as a part of a ruby (14.8.4.7.3). -/
  | inRuby
  /-- `[b]`: as a part of a warichu. -/
  | inWarichu
deriving DecidableEq, Repr, Inhabited

/-- What stands in annex L for a piece of the content itself. No name of PDF has this character (7.3.5, 0xb082f4f1), so no element is called
so. -/
def contentItem : String := "\x00"

/-- What an element can have in it, and what it can be in (table L.2). What is not here it cannot (annex L, 0xbf127458). -/
structure StructureRelation where
  name : String
  children : List (String × Occurrence)
  parents : List (String × Occurrence)
deriving Inhabited

end Pdf
