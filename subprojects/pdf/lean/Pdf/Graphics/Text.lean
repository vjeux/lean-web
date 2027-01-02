import Pdf.Graphics.Glyph

/-!
# Text (ISO 32000-2, 9.3 and 9.4)

A string is shown glyph by glyph, each at the place where the one before it has led to (9.4.3: 0x783aded7, 0xab7bd748, 0x9c664d1d).
-/

namespace Pdf

open Raster (Point Transform)

namespace Machine

/-- What one glyph is: an outline, or the content stream of a font of type 3 (9.6.4) with the transformation from its glyph space to the
device. -/
inductive ShownGlyph where
  | outline (path : Raster.Path)
  | content (stream : Object) (matrix : Transform)
  /-- The program of the font has it, and nobody can read it there: a page that shows it stops with this. -/
  | unread (stop : Stop)

/-- `Trm` (9.4.4, 0xd5bab01e; 9.4.2: 0x14f34390, 0x88646baa; 8.3.2.4: 0x154bb7c7, 0x154cad27): from text space to the device, with the size,
the scale and the rise of the text state (9.3.4: 0x8dbbdcd7, 0x96b0c1af; 9.3.7: 0x59e8de30, 0x0e92521f; 9.2.2: 0x77a02644, 0x25e68792).

It is a product of three matrices, so that text goes to user space first and from there to the device (9.4.1, 0xe2241168; 9.4.4: 0x10439b9f, 0x59a275a1). A font has its glyphs in one size, which is
1 unit here (9.2.2, 0x642ac408): at a size of 1 that is 1 unit of user space (0xcc25c104), and how large a glyph is on the page comes from all three together (0xfe410ba5). -/
def renderingMatrix (machine : Machine) : Transform :=
  let text := machine.state.text
  Matrix.concatenated ⟨text.size * text.scaling, 0, 0, text.size, 0,
      text.rise⟩ (Matrix.concatenated machine.textMatrix machine.state.matrix)

/-- `Tm` after a move along the line (9.4.4: 0xe11d7fda, 0x7f07dc52), which changes only where it leads to (9.4.2, 0x058706b4). -/
def moved (machine : Machine) (tx ty : Rat) : Machine :=
  { machine with textMatrix := Matrix.concatenated (Matrix.translation tx ty) machine.textMatrix }

/-- How far a glyph moves the text (9.4.4: 0xd8efa28a, 0x9390aa1d; 9.3.2, 0x6431a3c7; 9.3.3: 0x002f222b; 9.3.4, 0xa57167da; tables 103:
0xb27ea4a4, 0x43a4f342, 0xf27553d4, 0x9c843e5e). Lines go to the right, or down. 9.3.1, 0xe1f1695f; 9.7.4.3, 0xb672de72.

- It is a vector with a horizontal and a vertical part (9.2.4, 0x4fab79bb), of which the one across the line is 0. The width of a glyph is the room that it takes along the line (0x764d5b1f).
- `width` is `w0` or `w1` of the formulas, where an em is 1 (9.4.4, 0xf6479d4d), and the others are parameters of the text state (0xec2c3950, 0x64684a0e). The spacings are added to what the size has
  made of the width, so that the size says nothing of them (9.3.1, 0xc20a8055).
- Coordinates grow to the right and up (9.3.2, 0x5afa018c). So a spacing above 0 puts glyphs and words further apart in a horizontal line (0xc355bee3; 9.3.3, 0xaa461625), and closer together in a
  vertical one, where `w1` is below 0 (9.3.3, 0xfdeb9702). -/
def advance (text : TextState) (isVertical isSpace : Bool) (width : Rat) : Rat × Rat :=
  let along := width * text.size + text.charSpacing + (if isSpace then text.wordSpacing else 0)
  if isVertical then (0, along) else (along * text.scaling, 0)

/-- Show a string (table 107, 0xe2765caf; 9.2.2, 0xf4d5d9c9; 9.2.4: 0x8473874a, 0xa2e6bbe7; 9.4.2, 0x223f8d79): the glyphs with their
places, and the machine behind the last of them. Text that is not painted moves the place as well (9.3.6, 0xe69f123a). All parameters count
for fonts of type 3, too (9.3.1, 0x0a933fd0). `Trm` is made again for each glyph, by the `Tm` that the one before it has left (9.4.4, 0x6ae407bd). -/
def glyphsAt (machine : Machine) (font : Font) (program : Program) (shown : List Font.Shown) : List ShownGlyph × List ShownText × Machine :=
  let (glyphs, texts, machine) := shown.foldl (init := (([] : List ShownGlyph), ([] : List ShownText), machine))
      fun (before, texts, machine) one =>
    let base := Matrix.concatenated (Matrix.translation (-one.position.1) (-one.position.2)) machine.renderingMatrix
    let glyph : Option ShownGlyph := match font, one.glyph with

      | .type3 font, some (.inr stream) => some (.content stream (Matrix.concatenated font.matrix base))
      | _, some (.inl glyph) => match program.outline? glyph with
        | .ok path => path.map fun path => .outline (path.transform (Matrix.concatenated program.matrix base))
        | .error stop => some (.unread stop)
      | _, _ => none
    let (tx, ty) := advance machine.state.text font.isVertical one.isSpace one.advance
    (glyph.toList ++ before, ⟨one.code, one.text, machine.renderingMatrix, one.advance⟩ :: texts, machine.moved tx ty)
  (glyphs.reverse, texts.reverse, machine)

/-- The operators that show text move the text for a number between strings (table 107: 0x9d8221b5, 0xd3ca1b18, 0x00c4d4c6, 0x0679e6e4,
0x1080befd): by thousandths of the size, and back. It is `Tj` in the formulas of 9.4.4 (0x6422ee03). -/
def adjusted (machine : Machine) (isVertical : Bool) (amount : Rat) : Machine :=
  let text := machine.state.text
  let by' := -amount / 1000 * text.size
  if isVertical then machine.moved 0 by' else machine.moved (by' * text.scaling) 0

/-- What a glyph with an outline paints in a mode (table 104; 9.3.6: 0x2657b20c, 0x0011df52, 0x83cea708, 0x0a1a099c, 0xb7ac4756, 0xb9b52103;
9.2.3: 0x0919958f, 0x2f4c09d6, 0x806f670f). Its outline is a path like any other (9.2.3, 0xaf079aee): mode 0 fills it (table 104, 0x9b309bb0), 1 strokes it (0xe2f94017), 2 does first one and then the
other (0xa5154443), and 3 does neither (0x68be36a0). 4, 5, 6 and 7 paint as these do, and what they add to the clip is in `paintGlyphs`. -/
def markOf (overprints : Bool) (profile : Profile) (state : GraphicsState) (fill stroke : Option Paint) (path : Raster.Path) : List Mark :=
  let fills := [0, 2, 4, 6].contains state.text.mode
  let strokes := [1, 2, 5, 6].contains state.text.mode
  let filled := if fills then fill.map fun paint => Mark.object (.fill .nonzero path) paint state.look else none
  let stroked := if strokes then stroke.map fun paint => Mark.object (.stroke state.pen state.matrix path) paint (state.look true) else none
  match filled, stroked with
  -- 9.3.6: 0xd5c938db, 0xa0abab55
  | some filled, some stroked => [paintPath.both overprints profile state filled stroked]
  | some mark, none | none, some mark => [mark]
  | none, none => []

/-- The end of a text object (table 105, 0x6cefa690). If glyphs overlap, the later ones replace the earlier ones, unless `TK` is off: so the
whole object is a group that does that (9.3.8: 0xbbaaf00a, 0x71d3e20d, 0x1555fe29, 0x3e0d8af4, 0x79ad336c, 0x0dd0995a, 0xa8e23a4e,
0xf922c734, 0x1d70cf38), and what was set in it stays (0x337c0f59). Outlines for the clip count now, all together (9.3.6: 0x005c490f,
0x7c3d2996, 0x4e3b1242, 0xe59b6c79), and without any there is no clip (0xa976da3b). That is so for fonts of every type (9.6.4, 0x8983ec11). On a screen
`TK` says nothing, and glyphs are always painted over each other, as in both viewers (`docs/spec-issues/pdf-glyphs-that-overlap.md`).

`TK` is for glyphs of every kind of font (9.3.8, 0x883f9aaa). The clip is a part of the graphics state, so it holds until `Q` gives back an earlier one (9.3.6, 0x786eb5f4). -/
def endText (machine : Machine) (before : List Mark) (isForScreen : Bool := false) : Machine :=
  let state := machine.state
  let marks := match machine.marks with
    | [] => before
    | own => if state.text.knockout && !isForScreen then
        .group false true none own.reverse { state.look with clip := [], alpha := 1, blend := .normal
                                                             softMask := none, alphaIsShape := false, overprint := false } :: before
      else own ++ before
  let next := { machine with marks, textClip := [], hasTextClip := false, textMatrix := {}, lineMatrix := {} }
  if machine.textClip.isEmpty then next else next.withState (·.clipped .nonzero machine.textClip)

/-- `Td`: to the beginning of the next line (table 106: 0x8fd979b8, 0xab5c9cd6, 0x18efb3fe; 9.2.2: 0xf2bb53d4, 0x65e949a9; 9.4.2,
0x9a15fccd). What is shown behind it begins there (9.2.2, 0x4f2db8e0; 9.4.2, 0xc5578d8f). -/
def nextLine (machine : Machine) (tx ty : Rat) : Machine :=
  let matrix := Matrix.concatenated (Matrix.translation tx ty) machine.lineMatrix
  { machine with textMatrix := matrix, lineMatrix := matrix }

/-- What a text object has for the clip at its end, as Chromium's viewer takes it: nothing unless the mode of then is one that clips, and all of the page is hidden if the only glyphs had no
outline (spec 070 FR17; [`cpdf_streamcontentparser.cpp`](https://pdfium.googlesource.com/pdfium/+/0e1e2a6f7b72d979f6771d922c61c3c52323632a/core/fpdfapi/page/cpdf_streamcontentparser.cpp),
`Handle_EndText`). By the text both don't count, a mode that is changed back (9.3.6, 0x005c490f) and glyphs without outlines (0xa976da3b). -/
def textClipInChromium (machine : Machine) : Raster.Path :=
  if machine.state.text.mode < 4 then []
  else if machine.textClip.isEmpty && machine.hasTextClip then [⟨⟨0, 0⟩, [], true⟩]
  else machine.textClip

/-- The font with a name (7.8.3). Where the resources have none each viewer takes another one of the system, so for the standards profile text in it is wrong, and it has nothing in its place. -/
def fontNamed (context : Context) (name : String) : Object :=
  let none : Object := if context.profile = .standard then .null else Amiss.standIn
  match context.resource "Font" name with
  | .ok object => match context.place.follow object with
    | .dictionary _ => object
    | _ => none
  | .error _ => none

/-- An operator of the text state or for places of text (tables 103 and 106): what it makes of its operands, or nothing for operands that it
does not take. -/
def setText (context : Context) (machine : Machine) (operator : String) (operands : List Object) : Except Stop Machine := do
  let numbers := operands.filterMap Object.number?
  let set (f : TextState → TextState) : Machine := machine.withState fun state => { state with text := f state.text }
  match operator, operands, numbers with
  | "Tc", [_], [x] => return set fun text => { text with charSpacing := x }
  | "Tw", [_], [x] => return set fun text => { text with wordSpacing := x }
  -- 0x18138b06
  | "Tz", [_], [x] => return set fun text => { text with scaling := x / 100 }
  -- 0xc825382c, 0x9d5e8ff4; 9.3.5: 0x47f96cff, 0x51247369
  | "TL", [_], [x] => return set fun text => { text with leading := x }
  -- 0x8595551c, 0x3fb064c6; 9.2.2: 0x54ad1aa8, 0xa36a642b
  | "Tf", [.name name, _], [size] => return set fun text => { text with font := some (fontNamed context name), size }
  -- 0xb361c1f4
  | "Tr", [.integer mode], _ => if 0 ≤ mode && mode ≤ 7 then
    return set fun text => { text with mode := mode.toNat } else throw (wrong operator)
  -- 0x120b2550
  | "Ts", [_], [x] => return set fun text => { text with rise := x }
  | "Td", [_, _], [tx, ty] => return machine.nextLine tx ty
  -- 0x631d5395, 0x391895c7, 0x1132862b, 0xca414626
  | "TD", [_, _], [tx, ty] => return (set fun text => { text with leading := -ty }).nextLine tx ty
  -- 0xde607204, 0xe06cbb5d, 0xb9a0a53f, 0x3150750d
  | "Tm", [_, _, _, _, _, _], [a, b, c, d, e, f] => return { machine with textMatrix := ⟨a, b, c, d, e, f⟩
                                                                          lineMatrix := ⟨a, b, c, d, e, f⟩ }
  -- 0x972d1ae7, 0x95b3a511, 0x2ac7d679, 0xc3c2cc11, 0x82c39bda, 0x69392160
  -- 9.3.5, 0x9bde5071
  | "T*", [], _ => return machine.nextLine 0 (-machine.state.text.leading)
  | _, _, _ => throw (wrong operator)

/-- spec 070 FR12: `TD` and `T*` are what the text says that they are. -/
theorem next_line_with_leading (context : Context) (machine : Machine) :
    setText context machine "T*" [] = .ok (machine.nextLine 0 (-machine.state.text.leading)) := by
  simp [setText]
  rfl

end Machine

end Pdf
