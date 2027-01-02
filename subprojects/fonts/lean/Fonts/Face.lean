import Fonts.Family
import Fonts.Layout.HarfBuzz
import Fonts.Layout.Shape
import Fonts.InstanceMetrics
import Fonts.Woff.One
import Fonts.Woff.Two

/-!
# What a page asks a font

CSS lays out lines, and for that it asks a font for a few numbers: how wide a character is, how far lines are apart, how high `x` is, and how the glyphs of a run stand. And it asks a file what it says of itself, to choose one font
among several. This module answers these, with the sentence of OpenType that each answer comes from, for a font that came in a file of any of its four forms.

`FontFile.open` takes what was fetched, once for each resource, and `FontFile.face` a font of it; `Face.at` is the font at a place on its axes, once for each place; and `Sized` at a size. What is asked most is then there: the mapping of the characters and the widths of the glyphs. All
numbers are exact, in units of the font (`unitsPerEm`) or in pixels where a name says so; `Sized.scale` can count pixels as FreeType does instead. `Font.saysOfItself` has the names and the style of a font.
-/

namespace Fonts

open Layout

/-! ## A font from a file -/

/-- The form of a file by its first four bytes: WOFF 1.0 and 2.0 have signatures of their own, and every other file is an sfnt or a collection of them (`otff#table-directory/2`), or none. -/
inductive FileForm where
  | sfnt | collection | woff | woff2
deriving Repr, DecidableEq, Inhabited

def FileForm.of (file : ByteArray) : Read FileForm := do
  let first ← (Bytes.ofFile file).u32 0
  return if first = Woff.One.signature then .woff else if first = Woff.Two.signature then .woff2 else if first = (Tag.of "ttcf").code then .collection else .sfnt

/-- A file whose tables are as they are without compression, as `@font-face` has fetched it, and the form that it came in. Taking WOFF2 apart is most of the work with a font (50 ms for 100 kB): it is done once for each resource. -/
structure FontFile where
  form : FileForm
  /-- An sfnt, or a collection of them. -/
  data : ByteArray
  /-- How many fonts there are in it (`otff#ttc-header`). -/
  count : Nat
deriving Inhabited

/-- The file in any of its four forms, or why it is no font. The decoder of the browsers takes any bytes that fill up a block of WOFF2 (`docs/disagreements.md`, `woff2/a-byte-behind-the-last-block`), and so does this. -/
def FontFile.open (bytes : ByteArray) : Read FontFile := do
  let form ← FileForm.of bytes
  let data ← match form with
    | .woff => pure (← Woff.One.unpack bytes).font
    | .woff2 => pure (← Woff.Two.unpack bytes (takesAnyPadding := true)).font
    | .sfnt | .collection => pure bytes
  let count := (← Font.directories (.ofFile data)).size
  -- each font has a version that is known, and a directory that is whole
  for k in [0 : count] do let _ ← Font.ofFile data k
  if count = 0 then throw "a collection without a font"
  return { form, data, count }

/-- A font of a file with what is asked of it often: how many units an em has, how many glyphs there are, and what they are for its characters. -/
structure Face where
  font : Font
  /-- `head#`, the field `unitsPerEm`, which is never 0. -/
  unitsPerEm : Nat
  numGlyphs : Nat
  mapping : Cmap.Mapping

/-- The font in a file, or the one with a number in a collection; or why it is none. A font that a page can use has the tables that everything else here needs: `head`, `maxp`, `hhea` and `hmtx` (`otff#required-tables/1`), and it has
outlines or pictures in a form that is known. Nothing else is asked of it: what a browser's sanitizer refuses besides is not looked at yet (FR11). -/
def FontFile.face (file : FontFile) (index : Nat := 0) : Read Face := do
  let font ← Font.ofFile file.data index
  let _ ← font.horizontalMetrics
  return { font, unitsPerEm := (← font.head).unitsPerEm, numGlyphs := ← font.numGlyphs, mapping := ← font.mapping }

/-- The glyph of a character, or nothing for one that the font has not (`cmap#table-overview/4`): glyph 0 stands for those. -/
def Face.glyph? (f : Face) (c : Nat) : Option Nat := match f.mapping.glyph c with
  | .ok glyph => if glyph = 0 ∨ glyph ≥ f.numGlyphs then none else some glyph
  | .error _ => none

/-- Whether a font has a character. -/
def Face.has (f : Face) (c : Nat) : Bool := (f.glyph? c).isSome

/-! ## At a place on its axes -/

/-- An axis of a font with the values that it can have (`fvar#variationaxisrecord`), and whether the font asks that nobody shows it to a user (`fvar/VariationAxisRecord (values)/1`). -/
structure FaceAxis where
  tag : String
  least : Rat
  usual : Rat
  most : Rat
  isHidden : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- The axes of a font, none for one that does not vary (`fvar#`). -/
def Face.axes (f : Face) : Read (List FaceAxis) := do
  let some space ← f.font.variationSpace? | return []
  let of (x : Int) : Rat := mkRat x 0x10000
  return space.axes.toList.map fun a => { tag := a.axisTag.toString, least := of a.minValue, usual := of a.defaultValue, most := of a.maxValue, isHidden := a.flags.testBit 0 }

/-- A font at a place on its axes, with what the widths of its glyphs are made of. -/
structure Instance where
  face : Face
  /-- The values that somebody asks for, each in the units of its axis: of two for one axis the last one counts, one beyond the ends of an axis is the end, and an axis that the font has not is passed over. -/
  asked : List (String × Rat)
  place : Coordinates
  metrics : Metrics
  variations? : Option MetricsVariations
  outlines? : Option Outlines

/-- A font with a value for some of its axes, as `font-weight`, `font-width`, `font-style`, `font-optical-sizing` and `font-variation-settings` give them (`fvar#variation-instance-selection`). -/
def Face.at (f : Face) (asked : List (String × Rat) := []) : Read Instance := do
  let place ← f.font.instance (asked.map fun (tag, value) => (.of tag, ofDouble value))
  return { face := f, asked, place, metrics := ← f.font.horizontalMetrics, variations? := ← f.font.hvar?, outlines? := (f.font.outlines place).toOption }

/-- The advance of a glyph across, in units of the font (`hmtx#/5`, `hvar#processing/1`): by `HVAR` in an instance, or else by the phantom points of its outline. -/
def Instance.advance (i : Instance) (glyph : Nat) : Read Rat := Shaping.advance i.face.font i.place i.metrics i.variations? i.outlines? false glyph

/-- The advance of a character, or nothing for one that the font has not. It is that of the glyph by itself: how wide it is in a text, `Instance.run` says. -/
def Instance.advanceOf? (i : Instance) (c : Nat) : Read (Option Rat) := (i.face.glyph? c).mapM i.advance

/-- The advance of glyph 0, which stands for every character that the font has not (`cmap#table-overview/4`). -/
def Instance.missing (i : Instance) : Read Rat := i.advance 0

/-! ## Its lines -/

/-- How high the outline of a character reaches, as `x` and `H` for a font that does not say how high its letters are (CSS Values 4, `ex` and `cap`). -/
def Instance.heightOf? (i : Instance) (c : Nat) : Option Rat := do
  let box ← Shaping.boxOf? i.outlines? (← i.face.glyph? c)
  return box.top

/-- The numbers of a whole font in units, each at the instance (`mvar#value-tags`). -/
structure FaceMetrics where
  /-- Above the baseline, below it (below 0), and the gap to the next line, by the choice of `LineChoice`. -/
  lines : Metrics.LineMetrics
  /-- How high `x` is: `sxHeight` of `OS/2` (`os2#sxheight/2`), or what the outline of `x` says where that is 0 or not there, or nothing. CSS takes half an em for nothing. -/
  xHeight? : Option Rat
  /-- How high `H` is, in the same way: `sCapHeight` (`os2#scapheight/2`) or the outline. CSS takes the ascent for nothing. -/
  capHeight? : Option Rat
  /-- The advance of `0`, for `ch`, and of U+6C34, for `ic`. CSS takes half an em and an em for nothing. -/
  zero? : Option Rat
  water? : Option Rat
  /-- How many degrees the letters lean against the clock, below 0 for most italics (`post/Header/2`). -/
  italicAngle : Rat
  /-- The top of the line below letters, below 0 for most, and how thick it is (`post/Header/4,5`), in a font with `post`. -/
  underline? : Option (Rat × Rat)
  /-- The top of the line through letters and how thick it is (`os2#ystrikeoutposition/2`, `os2#ystrikeoutsize/2`), in a font with `OS/2`. -/
  strikeout? : Option (Rat × Rat)
  /-- How letters below and above the line are made smaller and moved (`os2#ysubscriptxsize/2`, `os2#ysuperscriptyoffset/2`). -/
  subscript? : Option Metrics.ScriptMetrics
  superscript? : Option Metrics.ScriptMetrics
deriving Inhabited

/-- What the whole font says at an instance. CSS Inline Layout 3, §3.2.1 and §3.2.2, recommends `LineChoice.css`. `LineChoice` also has what some libraries do; whether a browser does the same is for its comparison to say. -/
def Instance.faceMetrics (i : Instance) (choice : Metrics.LineChoice := .css) : Read FaceMetrics := do
  let f := i.face.font
  let os2? ← f.os2?
  let v? ← f.mvar?
  let at_ (tag : String) (stored : Int) : Read Rat := Metrics.valueAt v? i.place tag stored
  let height (tag : String) (stored? : Option Int) (c : Char) : Read (Option Rat) := do
    match stored?.filter (· ≠ 0) with
    | some own => some <$> at_ tag own
    | none => return i.heightOf? c.toNat
  let scripts (tags : List String) (values : List Int) (isBelow : Bool) : Read (Option Metrics.ScriptMetrics) := do
    match ← (tags.zip values).mapM fun (tag, value) => at_ tag value with
    | [xSize, ySize, xOffset, yOffset] => return some (Metrics.scripts i.face.unitsPerEm xSize ySize xOffset yOffset isBelow)
    | _ => return none
  let base? := os2?.map (·.base)
  return {
    lines := ← f.lineMetrics i.place choice
    xHeight? := ← height "xhgt" (os2?.bind (·.heights?) |>.map (·.sxHeight)) 'x'
    capHeight? := ← height "cpht" (os2?.bind (·.heights?) |>.map (·.sCapHeight)) 'H'
    zero? := ← i.advanceOf? 0x30
    water? := ← i.advanceOf? 0x6C34
    italicAngle := ← f.italicAngle i.asked
    underline? := ← f.underline? i.place
    strikeout? := ← base?.mapM fun t => return (← at_ "stro" t.yStrikeoutPosition, ← at_ "strs" t.yStrikeoutSize)
    subscript? := ← match base? with
      | some t => scripts ["sbxs", "sbys", "sbxo", "sbyo"] [t.ySubscriptXSize, t.ySubscriptYSize, t.ySubscriptXOffset, t.ySubscriptYOffset] true
      | none => pure none
    superscript? := ← match base? with
      | some t => scripts ["spxs", "spys", "spxo", "spyo"] [t.ySuperscriptXSize, t.ySuperscriptYSize, t.ySuperscriptXOffset, t.ySuperscriptYOffset] false
      | none => pure none }

/-! ## A run of text -/

/-- What a run is besides its characters: its script and its language, the way it goes, what CSS turns on and off, and the characters of the paragraph around it, for a word can be in two runs. -/
structure RunOptions where
  /-- The script by its name in ISO 15924, and the language by its tag of BCP 47. -/
  script : String := "Latn"
  language : String := ""
  direction : Direction := .leftToRight
  /-- Features by their tags, each with its value, 0 for one that is off, as `font-feature-settings`, `font-kerning` and `font-variant` give them (CSS Fonts 4 §7.2). The last word for a tag counts. -/
  features : List (String × Nat) := []
  before : List Nat := []
  after : List Nat := []
  /-- What an engine does where OpenType leaves it open: HarfBuzz, with which all three browsers shape, or the text alone (`{}`). -/
  profile : Profile := .harfBuzz
deriving Inhabited

/-- A glyph of a run. -/
structure RunGlyph where
  glyph : Nat
  /-- The first character that it stands for, as its number in the run, and the one behind the last. Glyphs that cannot be told apart have the same ones, and so have the letters of a ligature. -/
  first : Nat
  stop : Nat
  /-- How far the pen goes on, and where the glyph is from the pen: to the right, and up. -/
  advance : Rat
  x : Rat := 0
  y : Rat := 0
deriving Repr, DecidableEq, Inhabited

/-- The glyphs of a run in the order of the line, in units of the font (`ttochap1#text-processing-with-opentype-layout/1,3-5`). -/
def Instance.run (i : Instance) (text : List Nat) (o : RunOptions := {}) : Read (List RunGlyph) := do
  let (features, _) := HarfBuzz.asked (o.features.map fun (tag, value) => (tag, value, none))
  let options : TextOptions := { script := o.script, language := o.language, direction := o.direction, before := o.before, after := o.after, profile := o.profile, clusters := { isByGrapheme := true, isMonotone := true },
                                 features := if o.profile.default?.isSome then features else o.features.reverse }
  let glyphs ← i.face.font.layout i.place text options
  let isAcross := o.direction.isHorizontal
  let starts := (glyphs.map (·.cluster)).eraseDups.mergeSort (· ≤ ·)
  let stopOf (first : Nat) : Nat := (starts.find? (· > first)).getD text.length
  let (line, _) := glyphs.foldl (init := ((#[] : Array RunGlyph), (0 : Rat))) fun (line, pen) g =>
    let (x, y) := if isAcross then (g.x - pen, g.y) else (g.x, g.y + pen)
    (line.push { glyph := g.glyph, first := g.cluster, stop := stopOf g.cluster, advance := g.advance, x, y }, pen + g.advance)
  return line.toList

/-- How wide each part of a run is whose characters cannot be told apart: its first character, the one behind its last, and the width of its glyphs. A line can only end between two parts, and where two characters are in one part no caret
stands between them but by what the font or the client says (`gdef#ligature-caret-list-table`). -/
def parts (line : List RunGlyph) : List (Nat × Nat × Rat) :=
  (line.foldl (init := ([] : List (Nat × Nat × Rat))) fun all g => match all with
    | (first, stop, width) :: rest => if first = g.first then (first, stop, width + g.advance) :: rest else (g.first, g.stop, g.advance) :: all
    | [] => [(g.first, g.stop, g.advance)]).mergeSort fun a b => a.1 ≤ b.1

/-- The width of the characters from one to before another one, as they stand in this run. The glyphs of a part count as a whole with the characters that they stand for, each for the same share. A line that begins or ends there can have other
glyphs: who breaks a run shapes each half by itself. -/
def widthBetween (line : List RunGlyph) (first stop : Nat) : Rat :=
  (parts line).foldl (init := 0) fun sum (a, b, width) =>
    let count : Nat := min b stop - max a first
    if b ≤ a then sum else sum + width * mkRat count (b - a)

/-! ## At a size -/

/-- A length in pixels (`ttch01#converting-funits-to-pixels/4`). -/
def exactly (size : Rat) (unitsPerEm : Nat) (units : Rat) : Rat := units * size / (unitsPerEm : Rat)

/-- The same as FreeType has it where nothing is hinted: the pixels of a unit have 16 bits behind the point, halves up, and so has what comes out (`FT_Set_Char_Size`, `FT_Get_Advance`). -/
def freeType16 (size : Rat) (unitsPerEm : Nat) (units : Rat) : Rat :=
  let scale : Int := (size * 64 * 0x10000 / (unitsPerEm : Rat) + 1 / 2).floor
  mkRat ((units * scale / 64 + 1 / 2).floor) 0x10000

/-- An instance at a size in pixels for an em. -/
structure Sized where
  at_ : Instance
  size : Rat
  /-- How a length becomes pixels: as it is, or as an engine counts it (`freeType16`). -/
  scale : (size : Rat) → (unitsPerEm : Nat) → (units : Rat) → Rat := exactly

def Sized.pixels (s : Sized) (units : Rat) : Rat := s.scale s.size s.at_.face.unitsPerEm units

/-- The advance of a character in pixels, or nothing for one that the font has not. -/
def Sized.advanceOf? (s : Sized) (c : Nat) : Read (Option Rat) := return (← s.at_.advanceOf? c).map s.pixels

/-- The advance of the glyph for missing characters in pixels. -/
def Sized.missing (s : Sized) : Read Rat := return s.pixels (← s.at_.missing)

/-- Ascent, descent, gap, x-height and cap height in pixels, the descent above 0 as CSS counts it. Where the font says nothing and has no such letter, half an em is the x-height and the ascent the cap height (CSS Values 4, `ex` and `cap`). -/
structure SizedLines where
  ascent : Rat
  descent : Rat
  gap : Rat
  xHeight : Rat
  capHeight : Rat
deriving Repr, DecidableEq, Inhabited

def Sized.lines (s : Sized) (choice : Metrics.LineChoice := .css) : Read SizedLines := do
  let m ← s.at_.faceMetrics choice
  let ascent := s.pixels m.lines.ascender
  return { ascent, descent := s.pixels (-m.lines.descender), gap := s.pixels (max 0 m.lines.gap)
           xHeight := (m.xHeight?.map s.pixels).getD (s.size / 2), capHeight := (m.capHeight?.map s.pixels).getD ascent }

/-- A run in pixels. -/
def Sized.run (s : Sized) (text : List Nat) (o : RunOptions := {}) : Read (List RunGlyph) := do
  return (← s.at_.run text o).map fun g => { g with advance := s.pixels g.advance, x := s.pixels g.x, y := s.pixels g.y }

end Fonts
