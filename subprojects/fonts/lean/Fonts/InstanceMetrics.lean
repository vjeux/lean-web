import Fonts.Said

/-!
# What `hhea`, `vhea` and `post` say of an instance

The caret, the lines of vertical text, the line below letters and the angle of a font at a place on its axes. Their fields vary by the tags of `MVAR` (`mvar#value-tags`), and the angle with the axis `slnt`.
-/

namespace Fonts

/-- The caret of a font: how far it goes up for how far across, and by how much it is moved beside a glyph that leans. One that rises and does not run stands upright. -/
structure Caret where
  rise : Rat
  run : Rat
  offset : Rat
deriving Repr, DecidableEq, Inhabited

/-- The caret for horizontal text by `hhea`, or the one for vertical text by `vhea`, in a font that has the table; each of its three fields has a tag of `MVAR`.
[`hhea/table/10-12`, `mvar#value-tags/3`, `vhea#vhea-table-and-opentype-font-variations/1,2`] -/
def Font.caret? (f : Font) (instance_ : Coordinates) (isVertical : Bool := false) : Read (Option Caret) := do
  let v? ← f.mvar?
  let of (rise run offset : Int) (tags : String × String × String) : Read Caret := return {
    rise := ← Metrics.valueAt v? instance_ tags.1 rise, run := ← Metrics.valueAt v? instance_ tags.2.1 run, offset := ← Metrics.valueAt v? instance_ tags.2.2 offset }
  if isVertical then (← f.vhea?).mapM fun h => of h.caretSlopeRise h.caretSlopeRun h.caretOffset ("vcrs", "vcrn", "vcof")
  else if !Rules.has f "hhea" then return none
  else let h ← f.hhea; some <$> of h.caretSlopeRise h.caretSlopeRun h.caretOffset ("hcrs", "hcrn", "hcof")

/-- The lines of vertical text in a font with `vhea`, each with its tag of `MVAR`, and how far two of them are from each other: the width of the box of its ideographs and the gap, in a font that has such a box.
[`vhea#vhea-table-and-opentype-font-variations/1,2`, `vhea/VheaHeader, version 1.1/10`] -/
def Font.columns? (f : Font) (instance_ : Coordinates) : Read (Option (Metrics.LineMetrics × Option Rat)) := do
  let some h ← f.vhea? | return none
  let v? ← f.mvar?
  let lines : Metrics.LineMetrics := {
    ascender := ← Metrics.valueAt v? instance_ "vasc" h.vertTypoAscender, descender := ← Metrics.valueAt v? instance_ "vdsc" h.vertTypoDescender, gap := ← Metrics.valueAt v? instance_ "vlgp" h.vertTypoLineGap }
  return some (lines, (← f.ideographs? instance_).map fun i => i.em.right - i.em.left + lines.gap)

/-- The line below letters by `post`: its top and how thick it is, each with its tag of `MVAR`.
[`post#post-table-and-opentype-font-variations/1,2`] -/
def Font.underline? (f : Font) (instance_ : Coordinates) : Read (Option (Rat × Rat)) := do
  let some (_, t) ← f.known? (.of "post") Post.PostHeader.read | return none
  let v? ← f.mvar?
  return some (← Metrics.valueAt v? instance_ "undo" t.underlinePosition, ← Metrics.valueAt v? instance_ "unds" t.underlineThickness)

/-- How many degrees the letters lean against the clock. No tag of `MVAR` changes what `post` has: an instance that somebody asks for with another value on the axis `slnt` than its default has that value.
[`dvaraxistag_slnt#additional-information/11`, `post#post-table-and-opentype-font-variations/5-7`] -/
def Font.italicAngle (f : Font) (asked : List (String × Rat)) : Read Rat := do
  let stored : Rat := (← f.known? (.of "post") Post.PostHeader.read).elim 0 fun (_, t) => mkRat t.italicAngle 0x10000
  let some space ← f.variationSpace? | return stored
  let some axis := space.axes.toList.find? (·.axisTag = .of "slnt") | return stored
  let some value := ((asked.reverse.find? (·.1 = "slnt")).map (·.2)).bind (space.valueOn? "slnt") | return stored
  return if value = mkRat axis.defaultValue 0x10000 then stored else value

end Fonts
