import Fonts.Characters
import Fonts.Glyph
import Fonts.Names
import Fonts.Run.Metrics
import Fonts.Table.Merg

/-!
# The glyphs of a font, for whoever asks

`{"characters": [[65], [10084, 65039]], "of": "<path>"}`: the glyph of each character, 0 for one that the font has not, and the mappings that the font has, each with its platform, its encoding
and its language. A second number is a variation selector behind a character.

`{"merged": [3, 4, 9], "of": "<path>", "isRightToLeft": true}`: which glyphs of a run are handled as one, by `MERG`: how many, whether they are merged before they are smoothed, and their class.

`{"glyphs": [68, 79], "of": "<path>", "axes": [["wght", 650, 1]], "size": [20, 1]}`: for each glyph its name, its advance and its outline at a place on the axes, exact and in units of the font, or why
it has none; with a size its path, too, in pixels and y downwards. Each number is a fraction of two. `"rounding": "FreeType"` or `"skrifa"` asks for the numbers
that these engines have (`Fonts.Rounding`). `place` in the answer is where the instance is, each axis in 1/16384.
-/

namespace Fonts.Run

open Protocol

/-- The glyph of a character with what stands behind it. A sequence that the font does not have is the character alone. -/
private def glyphOf (m : Cmap.Mapping) (c : Nat) (selector? : Option Nat) : Read Nat := do
  match m.variations?, selector? with
  | some t, some selector => match ← t.find c selector with
    | some (some glyph) => return glyph
    | _ => m.glyph c
  | _, _ => m.glyph c

def charactersOf (f : Font) (request : Json) : Except String Json := do
  let all ← ((request.field? "characters").bind Json.arr?).getD [] |>.mapM fun
    | .arr [c] => match c.nat? with | some c => pure (c, none) | none => throw "a character is a number"
    | .arr [c, selector] => match c.nat?, selector.nat? with | some c, some selector => pure (c, some selector) | _, _ => throw "a character is a number"
    | _ => throw "a character has at most one selector"
  let user ← axesOf request
  -- the language of a mapping of the Macintosh platform is one of its numbers and one more
  let mappingJson (r : Cmap.EncodingRecord) : Read Json := do
    let b ← r.subtableOffset.bytes
    let format ← b.u16 0
    let language ← Rules.languageOf r
    let own : Json := if r.platformID = Platform.macintosh then optional (Cmap.macintoshLanguage? language) fun n => .num (n : Int) else .null
    return .arr [.num (r.platformID : Int), .num (r.encodingID : Int), .num (format : Int), own]
  let answer : Read Json := do
    let m ← f.mapping
    let glyphs ← all.mapM fun (c, selector?) => glyphOf m c selector?
    -- at a place on the axes other glyphs can stand in the place of these
    let glyphs ← if user.isEmpty then pure glyphs else f.requiredGlyphs (← f.instance (user.map fun (tag, value) => (.of tag, ofDouble value))) glyphs
    let mappings ← match ← f.known? (.of "cmap") Cmap.Header.read with
      | some (_, h) => do (← h.encodingRecords.toArray).toList.mapM mappingJson
      | none => pure []
    return .obj [("glyphs", numbers glyphs), ("mappings", .arr mappings)]
  match answer with
  | .ok answer => return answer
  | .error fault => return .obj [("fault", .str (words fault))]

/-- What the entries of `MERG` say of the glyphs of a run. Without the table all of them are merged (`merg#:5`), and so they are with one that is ignored, since its glyphs are out of order
(`merg#table-formats:3`). -/
def mergedOf (f : Font) (request : Json) : Except String Json := do
  let some run := ((request.field? "merged").bind Json.arr?).bind (·.mapM Json.nat?) | throw "glyphs are numbers"
  let isRightToLeft := ((request.field? "isRightToLeft").bind Json.bool?).getD false
  let answer : Read (List Merg.MergeGroup) := do
    let all : List Merg.MergeGroup := if run.isEmpty then [] else [⟨run.length, true, 0⟩]
    let some (_, h) ← f.known? (.of "MERG") Merg.MergHeader.read | return all
    let ranges ← match ← h.offsetToClassDefOffsets.get? with
      | some t => do (← t.classDefOffsets.toArray).toList.mapM fun l => do Common.ClassDef.ranges (← l.get)
      | none => pure []
    if !Merg.areInOrder ranges.flatten then return all
    let rows ← (← (← h.mergeDataOffset.get).mergeEntryRows.toArray).mapM (·.mergeEntries.toArray)
    let entry (a b : Nat) : Nat := ((rows[a]?.bind (·[b]?)).getD 0)
    return Merg.mergeGroups h.mergeClassCount (fun a b => .of (entry a b) isRightToLeft) (run.map (Common.classOf ranges.flatten))
  match answer with
  | .ok groups => return .obj [("groups", .arr (groups.map fun g => .arr [.num (g.size : Int), .bool g.mergeRequired, .num (g.mergeClass : Int)]))]
  | .error fault => return .obj [("fault", .str (words fault))]

private def kindName : PointKind → String
  | .on => "on" | .quadratic => "quadratic" | .cubic => "cubic"

private def pointJson (p : Raster.Point) : Json := .arr [fraction p.x, fraction p.y]

private def segmentJson : Raster.Segment → Json
  | .line p => .arr [pointJson p]
  | .quad c p => .arr [pointJson c, pointJson p]
  | .cubic c₁ c₂ p => .arr [pointJson c₁, pointJson c₂, pointJson p]

private def paintingJson : Cff.Table.Painting → Json
  | .filled => .str "filled"
  | .stroked width => .arr [.str "stroked", fraction width]

/-- The advance of a glyph at an instance: that of `hmtx` with what `HVAR` adds to it, or in a font with TrueType outlines and no `HVAR` the way between its phantom points, which vary with the
outline (`hvar#:1`). A font without `hmtx` has none. Engines have whole units. Below 0 skrifa has 0, and FreeType with `HVAR` a number that is 65,536 more. -/
private def advance? (f : Font) (outlines : Outlines) (instance_ : Coordinates) (rounding : Rounding) (glyph : Nat) : Read (Option Rat) := do
  if !Rules.has f "hmtx" then return none
  let stored : Rat := (← (← f.horizontalMetrics).get glyph).advance
  if instance_.all (· = 0) then return some stored
  let whole (isUnsigned : Bool) (x : Rat) : Rat := match rounding with
    | .exact => x
    | .freeType => if isUnsigned then ((x + 1 / 2).floor % 0x10000 : Int) else (x + 1 / 2).floor
    | .skrifa => max (x + 1 / 2).floor 0
  match ← f.hvar?, outlines with
  | some v, _ =>
    let (outer, inner) ← v.advanceRow glyph
    return some (whole true (stored + (← v.store.delta outer inner instance_ (rounding := rounding))))
  | none, .trueType s =>
    let options : OutlineOptions := {}
    let (g, _) ← s.glyph options.mostNesting [] glyph options.mostWork
    -- FreeType has the two points in 64ths before it takes the one from the other
    let part (x : Rat) : Rat := if rounding = .freeType then (x * 64 + 1 / 2).floor / 64 else x
    return some (whole false (part g.moved[1]!.1 - part g.moved[0]!.1))
  | none, _ => return some stored

/-- What a font says of one glyph. -/
private def glyphJson (f : Font) (outlines : Outlines) (name? : Nat → Option String) (instance_ : Coordinates) (size? : Option Rat) (options : OutlineOptions) (glyph : Nat) : Read Json := do
  let outline ← f.outline instance_ glyph { options with size? := size?.map fun size => (size, size) }
  let painting ← outlines.painting glyph
  let path ← match size?, painting with
    | some size, .filled => do
      let path ← f.path instance_ glyph size options
      pure (.arr (path.map fun c => .arr (pointJson c.start :: c.segments.map segmentJson)))
    | _, _ => pure .null
  return .obj [
    ("glyph", .num (glyph : Int)), ("name", ((name? glyph).map .str).getD .null), ("advance", ((← advance? f outlines instance_ options.rounding glyph).map fraction).getD .null),
    ("painting", paintingJson painting),
    ("points", .arr (outline.points.toList.map fun p => .arr [fraction p.x, fraction p.y, .str (kindName p.kind)])), ("ends", numbers outline.ends.toList), ("path", path)]

def glyphsOf (f : Font) (request : Json) : Except String Json := do
  let some all := ((request.field? "glyphs").bind Json.arr?).bind (·.mapM Json.nat?) | throw "glyphs are numbers"
  let user ← axesOf request
  let size? ← match request.field? "size" with
    | none => pure none
    | some (.arr [.num numerator, denominator]) => match denominator.nat? with
      | some (n + 1) => pure (some (mkRat numerator (n + 1)))
      | _ => throw "a fraction has a denominator above 0"
    | some _ => throw "a size is a fraction"
  let rounding ← match request.field? "rounding" with
    | none => pure .exact
    | some (.str "FreeType") => pure .freeType
    | some (.str "skrifa") => pure .skrifa
    | some _ => throw "numbers are rounded as in FreeType or skrifa"
  let isCurved := request.field? "curved" matches some (.bool true)
  let answer : Read Json := do
    let instance_ ← f.instance (user.map fun (tag, value) => (.of tag, ofDouble value))
    let outlines ← f.outlines instance_ (rounding := rounding)
    let names ← f.names
    return .obj [("place", .arr (instance_.toList.map .num)), ("glyphs", .arr (all.map fun glyph => match glyphJson f outlines names instance_ size? { rounding, isCurved } glyph with
      | .ok own => own
      | .error fault => .obj [("glyph", .num (glyph : Int)), ("fault", .str (words fault))]))]
  match answer with
  | .ok answer => return answer
  | .error fault => return .obj [("fault", .str (words fault))]

end Fonts.Run
