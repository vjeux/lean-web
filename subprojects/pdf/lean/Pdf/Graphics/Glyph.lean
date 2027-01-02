import Pdf.Graphics.Machine

/-!
# Glyphs that are content streams (ISO 32000-2, 9.6.4 and table 111)

A glyph of a Type 3 font is a content stream that is run where its string is shown (9.6.4: 0x137e5311, 0xb911f6de). Written from the sentences of 9.6.4 and of table 111, each named by its number or,
in the table, by its operator.
-/

namespace Pdf

open Raster (Transform)

/-- How a glyph description is run. -/
structure GlyphRun where
  resources : Dictionary
  /-- The graphics state in which it begins. It is saved before and comes back behind it (9.6.4, 0x72afec16), for whoever runs this keeps the state that was there. -/
  state : GraphicsState
  /-- Whether operators for colors say nothing in it from the beginning on (`Machine.isUncolored`). -/
  isUncolored : Bool
  data : ByteArray

namespace Machine

/-- The operator that a glyph description has to begin with (9.6.4, 0x7fc9f3ba; table 110, 0x8f2d16ae): `d0` for one with its own colors, `d1` for a shape alone, and where the stream goes on behind it.
Nothing for a stream that begins with something else: that breaks a rule, and is painted as it stands, for only `d1` takes colors away.

The numbers say how wide the glyph is, as `Widths` of the font does as well (table 111, 0xbf513fdb), and with a 0 behind that (0x19f432c6). Those of `d1` say also two corners of the smallest box
around all that the glyph paints (0xcd36f52c, 0xe36ef23f). Nothing here is measured by them (9.2.4, 0x28ef3759), so that a glyph is shown whole, too, whose box is smaller than it is: that breaks a
rule (table 111, 0xb882b329), and what comes of it is left to whoever shows the page (0x078d3e30; `docs/open-points.md`). -/
def glyphBeginning? (bytes : ByteArray) (limits : Limits) : Except Stop (Option (String × List Rat × Nat)) := do
  let ((operands, ending), next) ← objectsAt bytes 0 false limits.depth
  let .word operator := ending | return none
  let wanted := match operator with | "d0" => some 2 | "d1" => some 6 | _ => none
  let some wanted := wanted | return none
  match operands.mapM Object.number? with
  | some numbers => if numbers.length = wanted then return some (operator, numbers, next) else throw (wrong operator)
  | none => throw (wrong operator)

/-- Whether a glyph description has colors of its own in Chromium's viewer: as the last `d0` or `d1` in it says, wherever that stands, and not where it has none (`CPDF_Type3Char`). Behind an image in
the stream nobody looks for one here. -/
def isColoredInChromium (bytes : ByteArray) (limits : Limits) : Bool := go (bytes.size + 1) 0 false
where
  go : (fuel pos : Nat) → (found : Bool) → Bool
    | 0, _, found => found
    | fuel + 1, pos, found => match objectsAt bytes pos false limits.depth with
      | .ok ((_, .word operator), next) => if operator == "BI" || next ≤ pos then found else go fuel next (if operator == "d0" then true else if operator == "d1" then false else found)
      | _ => found

/-- How the glyph description that a string asks for is run, or nothing where nothing of it is shown. `matrix` leads from glyph space to the device.

- In the modes 3 and 7 text of such a font is not rendered, and in all others it is, by its descriptions (9.2.3, 0xe97c685f; 9.3.6: 0xb9b52103, 0xdfc9bb82). On a screen mode 7 shows it, as both viewers do
  (`docs/spec-issues/pdf-type-3-in-mode-7.md`).
- It begins with `FontMatrix` in front of text space as the transformation (9.6.4: 0xb010fa51, 0xf46e96ae), and with everything else as it was where the string is shown (0x281f34f4).
- What it uses by name is in its own resources, in those of its font, or in those around it (9.6.4, 0xa73ab9a9; 7.8.3, 0x383377d4).
- Behind `d0` a glyph has a shape and colors (table 111, 0x88b73711), and behind `d1` only a shape (0x1143fc05, 0x50a4521a): its color is the one that the text has where it is shown (0x0b5f58ba), all
  operators for colors are ignored, here and in every stream that is invoked from it (8.6.8: 0xc979a2b2, 0x53f628e2), and so they are in one that is shown from such a
  stream.
- One that is being painted now is not painted in itself (`Context.glyphs`).

In Chromium's viewer a line in a glyph has nothing of the line around the text: it is 1 wide, and has the color for everything else. Firefox's cuts a glyph off at the box that `d1` says.

On a screen the opacity around the text is for what the glyph paints in the text's color, and behind `d0` it begins opaque where it has a color of its own, as in both viewers. In Firefox's it
begins opaque with the text's color, too (`docs/spec-issues/pdf-opacity-around-glyphs.md`). -/
def glyphRun? (context : Context) (machine : Machine) (font : Font) (stream : Object) (matrix : Transform) : Except Stop (Option GlyphRun) := do
  if machine.state.text.mode = 3 || machine.state.text.mode = 7 && !context.isForScreen then return none
  if (context.place.identifier? stream).any context.glyphs.contains then return none
  -- Table 110, 0xa118e945
  let .stream entries data := context.place.follow stream | throw Font.wrong
  let ofGlyph := match (context.place.find? entries "Resources").map context.place.follow with | some (.dictionary own) => some own | _ => none
  let ofFont := match font with | .type3 own => own.resources | _ => none
  let bytes ← decoded context.place entries data context.limits
  let beginning ← glyphBeginning? bytes context.limits
  let state := { machine.state with matrix }
  let text := machine.state
  let fills := text.nonstroking.opacity.getD text.nonstrokingAlpha
  let strokes := text.stroking.opacity.getD text.strokingAlpha
  let viewer := if context.isForScreen then some context.profile else none
  let isColored := beginning.any (·.1 == "d0")
  let inFirefox (around : Rat) : Rat := if isColored then 1 else around
  let of (inChromium inFirefox text : Rat) : Rat := ((byViewers viewer (.ok inChromium) (.ok inFirefox) (.ok text)).toOption).getD text
  let state := if viewer.isNone then state else
    { state with strokingAlpha := of 1 (inFirefox strokes) strokes, nonstrokingAlpha := of 1 (inFirefox fills) fills
                 stroking := { state.stroking with opacity := some (of fills (inFirefox strokes) strokes) }
                 nonstroking := { state.nonstroking with opacity := some (of fills (inFirefox fills) fills) } }
  let state := match viewer, beginning with
    | some .chromium, _ => { state with pen := {}, stroking := state.nonstroking }
    | some .firefox, some ("d1", [_, _, left, low, right, high], _) =>
      if left = right || low = high then state else state.clipped .nonzero (Rectangle.path ⟨min left right, min low high, max left right, max low high⟩ matrix)
    | _, _ => state
  return some {
    resources := context.glyphResources ofGlyph ofFont
    state
    isUncolored := machine.isUncolored || if viewer = some .chromium then !isColoredInChromium bytes context.limits else beginning.any (·.1 == "d1")
    data := match beginning with | some (_, _, next) => bytes.extract next bytes.size | none => bytes }

/-- `d0` and `d1` anywhere but at the beginning of a glyph description, which `glyphRun?` has read already: they are only permitted there (table 111: 0x3b5f44a5, 0x853ed881; 9.6.4, 0xf4d1ca6d). Operands that they
don't take are said first. -/
def glyphOperator (_context : Context) (_machine : Machine) (operator : String) (operands : List Object) : Except Stop Machine :=
  let wanted := if operator == "d0" then 2 else 6
  if operands.length = wanted && (operands.mapM Object.number?).isSome then .error (.wrong ⟨0, .misplaced operator⟩) else .error (wrong operator)

end Machine

end Pdf
