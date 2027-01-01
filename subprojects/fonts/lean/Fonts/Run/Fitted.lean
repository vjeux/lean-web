import Fonts.Interpreter.Engine.Fit
import Fonts.Run.Metrics

/-!
# Glyphs that instructions fitted to the grid

`{"fit": [0, 95], "of": "<path>", "size": [768, 768], "axes": [["wght", 650, 1]], "version": 35, "how": ["grayscale"], "pixels": [0, -3, 12, 16]}`: each glyph from the first number to the last one after its instructions, at a
size in 1/64 of a pixel for an em. An answer has its advances across and down and its points in 1/64 of a pixel, the last point of each contour and the two words of its scan converter; with `pixels`, a first column, a first row, a
width and a height, also the rows of its bitmap from the bottom, a digit for each pixel. `version` is the number that `GETINFO` answers, and `how` the names of what it can answer besides: `gray`, `stripes` for ClearType,
`gray-stripes`, `compatible`, `smoothed`, `reversed`, `between` for text between pixels, `symmetric`, `vertical` and `rotated`, and `linear` for advances that no program changes. The glyphs are fitted one after the other, as the points
of the twilight zone stay.

With `rounding` the programs run as in an engine, `FreeType` or `skrifa`, and not as the pages say; the answer has the `place` of the font on its axes, in 1/65536. With `beside` each instruction is also done as the pages say, from the
same machine: `steps` is how many these were, and `notes` what an engine has otherwise: the instruction with its flags, the part of the machine, the largest distance and how often that was so.
-/

namespace Fonts.Run

open Protocol TrueType

/-- What a request says about how glyphs are drawn. -/
private def optionsOf (request : Json) : Except String FitOptions := do
  let some (.arr [width, height]) := request.field? "size" | throw "a size is a width and a height in 1/64 of a pixel"
  let (some width, some height) := (width.nat?, height.nat?) | throw "a size is a width and a height in 1/64 of a pixel"
  let how := (((request.field? "how").bind Json.arr?).getD []).filterMap fun | .str s => some s | _ => none
  let is := how.contains
  return { ppemX := mkRat width 64, ppemY := mkRat height 64, isRotated := is "rotated", rendering := {
    version := ((request.field? "version").bind Json.nat?).getD 42, isGrayscale := is "gray", isClearType := is "stripes", hasCompatibleWidths := is "compatible", isSymmetricallySmoothed := is "smoothed"
    isBgr := is "reversed", isSubpixelPositioned := is "between", isSymmetric := is "symmetric", isGrayClearType := is "gray-stripes", isVertical := is "vertical", isLinear := is "linear" } }

/-- One glyph as an answer. -/
private def fittedJson (glyph : Nat) (g : FittedGlyph) (options : FitOptions) (pixels? : Option (Int × Int × Nat × Nat)) : Read Json := do
  let whole (x : Rat) : Json := .num (x * 64).num
  let rows : List (String × Json) ← match pixels? with
    | some (left, bottom, width, height) => do
      let all ← g.bitmap options left bottom width height
      pure [("rows", .arr (all.toList.map fun row => .str (String.ofList (row.toList.map fun isOn => if isOn then '1' else '0'))))]
    | none => pure []
  let start := (g.zone.current[g.size]?.getD (0, 0)).1
  let points := (List.range g.size).map fun k =>
    let (x, y) := g.zone.current[k]?.getD (0, 0)
    .arr [.num (x - start), .num y, .num (if g.zone.isOn[k]?.getD true then 1 else 0)]
  return .obj ([("glyph", .num (glyph : Int)), ("advance", .arr [whole g.advances.1, whole g.advances.2]), ("points", .arr points), ("ends", numbers g.zone.ends.toList), ("scan", numbers [g.scanControl, g.scanType])] ++ rows)

def fittedOf (f : Font) (request : Json) : Except String Json := do
  let some (.arr [first, last]) := request.field? "fit" | throw "the first glyph and the last one"
  let (some first, some last) := (first.nat?, last.nat?) | throw "the first glyph and the last one"
  let options ← optionsOf request
  let user ← axesOf request
  let pixels? ← match request.field? "pixels" with
    | some (.arr [.num left, .num bottom, width, height]) => match width.nat?, height.nat? with
      | some width, some height => pure (some (left, bottom, width, height))
      | _, _ => throw "a bitmap has a first column, a first row, a width and a height"
    | some _ => throw "a bitmap has a first column, a first row, a width and a height"
    | none => pure none
  let numbers ← match request.field? "rounding" with
    | none => pure Fonts.Rounding.exact
    | some (.str "FreeType") => pure .freeType
    | some (.str "skrifa") => pure .skrifa
    | some _ => throw "the programs are run by `FreeType` or `skrifa`, or as the pages say without it"
  let isBeside := request.field? "beside" matches some (.bool true)
  -- one glyph after the other, as what one leaves can be there for the next one
  let all {F : Type} (font : F) (fit : F → Nat → Read (FittedGlyph × F)) : Read (List Json × F) := do
    let mut (font, out) := (font, #[])
    for glyph in [first : last + 1] do
      match fit font glyph with
      | .ok (g, next) =>
        font := next
        out := out.push (← fittedJson glyph g options pixels?)
      | .error fault => out := out.push (.obj [("glyph", .num (glyph : Int)), ("fault", .str (words fault))])
    return (out.toList, font)
  let noted (m : Machine) : List (String × Json) := if !isBeside then [] else
    [("steps", .num (m.steps : Int)), ("notes", .arr (m.notes.toList.map fun n => .arr [.str n.instruction, .str n.part, .num (n.most : Int), .num (n.count : Int)]))]
  let answer : Read Json := do
    let instance_ ← f.instance (user.map fun (tag, value) => (.of tag, ofDouble value))
    let own : Read (List (String × Json)) := match numbers with
      | .exact => do
        let some font ← Fitter.of? f instance_ options | return [("glyphs", .null)]
        return [("glyphs", .arr (← all font fun font glyph => font.fit glyph).1)]
      | _ => do
        let some font ← Engine.Fitter.of? f instance_ numbers options (step := if isBeside then Engine.stepBeside else Engine.step) | return [("glyphs", .null)]
        let (glyphs, font) ← all font fun font glyph => font.fit glyph
        return ("glyphs", .arr glyphs) :: noted font.machine
    return .obj (("place", .arr (instance_.toList.map .num)) :: match own with
      | .ok own => own
      | .error fault => [("fault", .str (words fault))])
  match answer with
  | .ok answer => return answer
  | .error fault => return .obj [("fault", .str (words fault))]

end Fonts.Run
