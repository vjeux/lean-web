import Fonts.Color.Svg
import Fonts.Rules.Test

/-!
# Color glyphs

Each place of the pages `colr` and `cpal` that `Fonts.Color` goes by, on fonts of a few hundred bytes, and what the page `svg` says around a document. Glyph 0 of these fonts is a square
from (0, 0) to (500, 700), and glyph 2 the same moved 100 to the right.
-/

namespace Fonts.Colr.Test

open Fonts.FileTest Fonts.Rules.Test Raster

/-! ## Tables in bytes -/

/-- A number of three bytes. -/
def u24 (n : Nat) : List UInt8 := [n / 0x10000 % 0x100, n / 0x100 % 0x100, n % 0x100].map UInt8.ofNat

/-- A color line: its extend mode and its stops, each with its offset and alpha in 2.14 and the entry of its color. -/
def line (extend_ : Nat) (stops : List (Int × Nat × Int)) : List UInt8 :=
  [UInt8.ofNat extend_] ++ words [stops.length] ++ stops.flatMap fun (offset, index, alpha) => words [offset, index, alpha]

/-- A paint, with what it leads to behind it. -/
inductive P where
  /-- The bytes of a paint that leads to nothing, as they are. -/
  | raw (bytes : List UInt8)
  | layers (count first : Nat)
  | solid (index : Nat) (alpha : Int := 0x4000)
  | linear (line : List UInt8) (points : List Int)
  | radial (line : List UInt8) (numbers : List Int)
  | sweep (line : List UInt8) (numbers : List Int)
  | glyph (id : Nat) (child : P)
  | colrGlyph (id : Nat)
  | transform (matrix : List Int) (child : P)
  | translate (dx dy : Int) (child : P)
  | rotate (angle : Int) (child : P)
  | composite (mode : Nat) (source backdrop : P)

/-- The bytes of a paint: its own fields, and then what its offsets lead to, in their order. -/
def P.bytes : P → List UInt8
  | .raw bytes => bytes
  | .layers count first => [1, UInt8.ofNat count] ++ long first
  | .solid index alpha => [2] ++ words [index, alpha]
  | .linear l points => [4] ++ u24 16 ++ words points ++ l
  | .radial l numbers => [6] ++ u24 16 ++ words numbers ++ l
  | .sweep l numbers => [8] ++ u24 12 ++ words numbers ++ l
  | .glyph id child => [10] ++ u24 6 ++ words [id] ++ child.bytes
  | .colrGlyph id => [11] ++ words [id]
  | .transform matrix child => let inner := child.bytes; [12] ++ u24 7 ++ u24 (7 + inner.length) ++ inner ++ matrix.flatMap fun n => long (n % 0x100000000).toNat
  | .translate dx dy child => [14] ++ u24 8 ++ words [dx, dy] ++ child.bytes
  | .rotate angle child => [24] ++ u24 6 ++ words [angle] ++ child.bytes
  | .composite mode source backdrop => let s := source.bytes; [32] ++ u24 8 ++ [UInt8.ofNat mode] ++ u24 (8 + s.length) ++ s ++ backdrop.bytes

/-- `COLR` of version 1: its color glyphs, each with its number and its paint; the paints of its layer list; its clip boxes, each for some glyphs; and records of version 0 beside them,
each glyph with its layers, a glyph and an entry each. -/
def colr (glyphs : List (Nat × P)) (layers : List P := []) (clips : List (Nat × Nat × List Int) := []) (old : List (Nat × List (Nat × Nat)) := [])
    (map : List UInt8 := []) (deltas : List UInt8 := []) : List UInt8 :=
  let places {α : Type} (all : List α) (size : α → Nat) (start : Nat) : List Nat := (List.range all.length).map fun k => start + ((all.take k).map size).foldl (· + ·) 0
  let list := let records := 4 + 6 * glyphs.length
    let paints := glyphs.map (·.2.bytes)
    long glyphs.length ++ ((glyphs.zip (places paints List.length records)).flatMap fun ((glyph, _), at_) => words [glyph] ++ long at_) ++ paints.flatten
  let layerList := if layers.isEmpty then [] else let paints := layers.map P.bytes
    long layers.length ++ (places paints List.length (4 + 4 * layers.length)).flatMap long ++ paints.flatten
  -- a fifth number of a box is the first one of its deltas
  let clipList := if clips.isEmpty then [] else let records := 5 + 7 * clips.length
    let boxes := clips.map fun (_, _, box) => if box.length = 4 then [1] ++ words box else [2] ++ words (box.take 4) ++ long (box.getD 4 0).toNat
    [1] ++ long clips.length ++ ((clips.zip (places boxes List.length records)).flatMap fun ((first, last, _), at_) => words [first, last] ++ u24 at_) ++ boxes.flatten
  let bases := (old.zip (places old (·.2.length) 0)).flatMap fun ((glyph, all), first) => words [glyph, first, all.length]
  let oldLayers := old.flatMap fun (_, all) => all.flatMap fun (glyph, index) => words [glyph, index]
  let at_ := 34
  let (basesAt, layersAt) := (if old.isEmpty then 0 else at_, if old.isEmpty then 0 else at_ + bases.length)
  let listAt := at_ + bases.length + oldLayers.length
  let (layerListAt, clipListAt) := (if layers.isEmpty then 0 else listAt + list.length, if clips.isEmpty then 0 else listAt + list.length + layerList.length)
  let mapAt := listAt + list.length + layerList.length + clipList.length
  words [1, old.length] ++ long basesAt ++ long layersAt ++ words [(old.flatMap (·.2)).length] ++ long listAt ++ long layerListAt ++ long clipListAt ++
    long (if map.isEmpty then 0 else mapAt) ++ long (if deltas.isEmpty then 0 else mapAt + map.length) ++ bases ++ oldLayers ++ list ++ layerList ++ clipList ++ map ++ deltas

/-- `CPAL` of version 0 with these palettes, each with its colors as red, green, blue and alpha. -/
def cpal (palettes : List (List (Nat × Nat × Nat × Nat))) : List UInt8 :=
  let n := (palettes.headD []).length
  words [0, n, palettes.length, n * palettes.length] ++ long (12 + 2 * palettes.length) ++ words ((List.range palettes.length).map fun k => ((k * n : Nat) : Int)) ++
    palettes.flatten.flatMap fun (red, green, blue, alpha) => [blue, green, red, alpha].map UInt8.ofNat

/-- Red, green, blue, and black, white and half of red. -/
def colors : List (Nat × Nat × Nat × Nat) := [(255, 0, 0, 255), (0, 255, 0, 255), (0, 0, 255, 255), (0, 0, 0, 255), (255, 255, 255, 255), (255, 0, 0, 128)]

/-- A font with these tables of color, which has an axis if it is `varying`. -/
def font (table : List UInt8) (palettes : List (List (Nat × Nat × Nat × Nat)) := [colors]) (own : Tables := plain) : Tables :=
  own ++ [("COLR", table)] ++ if palettes.isEmpty then [] else [("CPAL", cpal palettes)]

/-- A color as four numbers of 255ths, light and alpha multiplied into it: exact for 0 and 255. -/
def bytesOf (c : Color) : List Int := [c.red, c.green, c.blue, c.alpha].map fun x => (x * 255 + 1 / 2).floor

/-- The colors of a glyph at some points, or nothing where the font has no color glyph for it; `palette` and `foreground` as a client says them. -/
def paintedAt (tables : Tables) (glyph : Nat) (points : List (Rat × Rat)) (palette : Nat := 0) (foreground : Color := { alpha := 1 }) : Option (Option (List (List Int))) :=
  (do
    let f ← Font.ofFile (file tables)
    let some (s, h) ← source? f #[] palette foreground | return none
    let some g ← glyph? s h glyph | return none
    return some (points.map fun (x, y) => bytesOf (g.color 2 ⟨x, y⟩)) : Read _).toOption

def red : List Int := [255, 0, 0, 255]
def green : List Int := [0, 255, 0, 255]
def blue : List Int := [0, 0, 255, 255]
def clear : List Int := [0, 0, 0, 0]

/-- A glyph of the square with a solid color. -/
def filled (index : Nat) (alpha : Int := 0x4000) (glyph : Nat := 0) : P := .glyph glyph (.solid index alpha)

/-- Points left of the moved square, in both, right of the first one, and beyond both. -/
def across : List (Rat × Rat) := [(50, 50), (300, 50), (550, 50), (700, 50)]

/-! ## Colors and palettes -/

/-- spec 064 FR5: the colors of a palette (`cpal#palette-entries-and-color-records`), the color of the text for 0xFFFF (`colr#colors-and-solid-color-fills/3`), and an alpha of the paint
that is multiplied into the entry's and cut to 0 and 1 (`colr#color-references-colorstop-and-colorline/7`). A quarter of red is 64 of 255 with alpha. -/
def colors_of_palettes : Bool :=
  let of (paint : P) (palette : Nat := 0) (foreground : Color := { alpha := 1 }) := paintedAt (font (colr [(1, paint)]) [colors, colors.reverse]) 1 [(50, 50)] palette foreground
  of (filled 0) = some (some [red]) && of (filled 0) 1 = some (some [[128, 0, 0, 128]]) && of (filled 1) = some (some [green]) && of (filled 0x5) = some (some [[128, 0, 0, 128]]) &&
  of (filled 0xFFFF) = some (some [[0, 0, 0, 255]]) && of (filled 0xFFFF 0x2000) (foreground := { blue := 1, alpha := 1 }) = some (some [[0, 0, 128, 128]]) &&
  of (filled 0 0x1000) = some (some [[64, 0, 0, 64]]) && of (filled 0 (-0x4000)) = some (some [clear]) && of (filled 0 0x7FFF) = some (some [red]) &&
  -- a palette that the font has not is its first one, and an entry that it has not is no color
  of (filled 0) 7 = some (some [red]) && of (filled 0) 2 = some (some [red]) && of (filled 99) = some (some [clear])

#guard colors_of_palettes

/-- spec 064 FR5: the color of the text with an alpha of the paint, which is cut to 0 and 1 (`colr#color-references-colorstop-and-colorline/7`): each of its parts by itself. Black is the color
of the text where nobody says one. -/
def colors_of_the_text : Bool :=
  let of (alpha : Rat) := ({ foreground := ⟨4 / 5, 2 / 5, 1 / 5, 1⟩ } : Palette).color? 0xFFFF alpha
  of (1 / 2) = some ⟨2 / 5, 1 / 5, 1 / 10, 1 / 2⟩ && of (7 / 4) = some ⟨4 / 5, 2 / 5, 1 / 5, 1⟩ && of (-1) = some .clear && ({} : Palette).color? 0xFFFF = some ⟨0, 0, 0, 1⟩

#guard colors_of_the_text

/-- spec 064 FR5: without `CPAL` the font has no color glyphs (`colr#overview`), and a glyph that `COLR` has not is none of them either. -/
def tables_without_palettes : Bool :=
  paintedAt (font (colr [(1, filled 0)]) []) 1 [(50, 50)] = some none && paintedAt (font (colr [(1, filled 0)])) 2 [(50, 50)] = some none

#guard tables_without_palettes

/-- spec 064 FR5: the layers of version 0, the first at the bottom (`colr#baseglyph-and-layer-records`, `colr#layering`): a red square, and over it the green one moved to the right. One whose
glyph or color the font has not is nothing. Where a glyph has both, version 1 counts (`colr#mixing-version-0-and-version-1-formats/7,8`). -/
def layers_of_version_0 : Bool :=
  let of (layers : List (Nat × Nat)) (glyphs : List (Nat × P) := []) := paintedAt (font (colr glyphs (old := [(1, layers)]))) 1 across
  of [(0, 0), (2, 1)] = some (some [red, green, green, clear]) && of [(2, 1), (0, 0)] = some (some [red, red, green, clear]) && of [(0, 0xFFFF)] = some (some [[0, 0, 0, 255], [0, 0, 0, 255], clear, clear]) &&
  of [(0, 0), (9, 1)] = some (some [red, red, clear, clear]) && of [(0, 99), (2, 1)] = some (some [clear, green, green, clear]) &&
  of [(0, 0)] [(1, filled 2 (glyph := 2))] = some (some [clear, blue, blue, clear])

#guard layers_of_version_0

/-! ## Color lines -/

def r : Color := ⟨1, 0, 0, 1⟩
def g : Color := ⟨0, 1, 0, 1⟩
def b : Color := ⟨0, 0, 1, 1⟩

/-- spec 064 FR5: the color of a line at a number (`colr#color-lines`), by the page's own example of two stops at 0.2 and 1.5: between them the colors are mixed, below and above them
the extend mode says (`colr#color-lines/17,18`). Repeat goes on with the first color after the last stop, and reflect back from it. -/
def colors_of_lines : Bool :=
  let line (extend_ : Nat) : Line := { extend_, stops := [(3 / 2, b), (1 / 5, r)] }
  let at_ (extend_ : Nat) (t : Rat) : Color := (line extend_).color t
  [0, 1 / 5, 3 / 2, 2].map (at_ Extend.EXTEND_PAD) = [r, r, b, b] && at_ Extend.EXTEND_PAD (17 / 20) = mix r b (1 / 2) &&
  -- repeat: (1.5, 2.8] begins again at 0.2, and [-1.1, 0.2) ends with 1.5
  at_ Extend.EXTEND_REPEAT (3 / 2 + 1 / 10) = at_ Extend.EXTEND_PAD (1 / 5 + 1 / 10) && at_ Extend.EXTEND_REPEAT (14 / 5) = b && at_ Extend.EXTEND_REPEAT (1 / 5 - 1 / 10) = at_ Extend.EXTEND_PAD (3 / 2 - 1 / 10) &&
  at_ Extend.EXTEND_REPEAT (-11 / 10) = r && at_ Extend.EXTEND_REPEAT (3 / 2 + 13 / 10 + 1 / 10) = at_ Extend.EXTEND_PAD (1 / 5 + 1 / 10) &&
  [Extend.EXTEND_REPEAT, Extend.EXTEND_REFLECT].all (fun extend_ => [1 / 5, 3 / 2].map (at_ extend_) = [r, b]) &&
  -- reflect: … CBA ABC CBA …
  at_ Extend.EXTEND_REFLECT (3 / 2 + 1 / 10) = at_ Extend.EXTEND_PAD (3 / 2 - 1 / 10) && at_ Extend.EXTEND_REFLECT (14 / 5) = r && at_ Extend.EXTEND_REFLECT (3 / 2 + 13 / 10 + 1 / 10) = at_ Extend.EXTEND_PAD (1 / 5 + 1 / 10) &&
  at_ Extend.EXTEND_REFLECT (3 / 2 + 26 / 10 + 1 / 10) = at_ Extend.EXTEND_PAD (3 / 2 - 1 / 10) &&
  at_ Extend.EXTEND_REFLECT (1 / 5 - 1 / 10) = at_ Extend.EXTEND_PAD (1 / 5 + 1 / 10) && at_ Extend.EXTEND_REFLECT (1 / 5 - 13 / 10 - 1 / 10) = at_ Extend.EXTEND_PAD (3 / 2 - 1 / 10) &&
  -- an extend mode that nobody knows is pad (`colr#color-references-colorstop-and-colorline/31`)
  [0, 2, 14 / 5].map (at_ 7) = [r, b, b]

#guard colors_of_lines

/-- spec 064 FR5: stops at one offset (`colr#color-lines/25-27`): below it the first one counts and at it and above the last one, and the others are ignored; with repeat or reflect a line whose
stops all have one offset is no line (`colr#color-lines/43`). One stop is the color of the whole line, and without stops it is clear (`colr#color-lines`). -/
def stops_at_one_offset : Bool :=
  let l : Line := { stops := [(1 / 2, r), (1 / 2, g), (1 / 2, b), (1, g)] }
  [0, 1 / 2, 3 / 4].map l.color = [r, b, mix b g (1 / 2)] &&
  ({ stops := [(1 / 2, r), (1 / 2, b)] } : Line).isWellFormed && !({ extend_ := Extend.EXTEND_REPEAT, stops := [(1 / 2, r), (1 / 2, b)] } : Line).isWellFormed &&
  !({ extend_ := Extend.EXTEND_REFLECT, stops := [(1 / 2, r), (1 / 2, b)] } : Line).isWellFormed && ({ extend_ := Extend.EXTEND_REPEAT, stops := [(1 / 2, r)] } : Line).isWellFormed &&
  [0, 1, 7].map ({ extend_ := Extend.EXTEND_REPEAT, stops := [(1 / 2, g)] } : Line).color = [g, g, g] && ({} : Line).color 0 = .clear && ({} : Line).isWellFormed

#guard stops_at_one_offset

/-! ## Gradients -/

/-- spec 064 FR5: a linear gradient (`colr#linear-gradients`): the number of a point is where the line through it in the direction of p₀p₂ meets p₀p₁. Two points that are the same, or p₂ on
the line p₀p₁, make no gradient (`colr#linear-gradients/12,13`). -/
def linear_gradients : Bool :=
  let at_ (p₂ p : Point) := linear? ⟨0, 0⟩ ⟨100, 0⟩ p₂ p
  at_ ⟨0, 100⟩ ⟨50, 77⟩ = some (1 / 2) && at_ ⟨0, 100⟩ ⟨200, -5⟩ = some 2 && at_ ⟨100, 100⟩ ⟨80, 30⟩ = some (1 / 2) && at_ ⟨-30, 60⟩ ⟨20, 40⟩ = some (2 / 5) &&
  at_ ⟨0, 0⟩ ⟨5, 5⟩ = none && at_ ⟨200, 0⟩ ⟨5, 5⟩ = none && linear? ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 100⟩ ⟨5, 5⟩ = none &&
  -- away from the origin: p₀ with 2/5 of (100, 20) and 3/10 of (-10, 100)
  linear? ⟨10, 20⟩ ⟨110, 40⟩ ⟨0, 120⟩ ⟨47, 58⟩ = some (2 / 5)

#guard linear_gradients

/-- spec 064 FR5: a radial gradient by the steps of the page (`colr#radial-gradients/7`): the greatest ω whose circle has a radius above 0 and goes through the point. Circles that are the
same, and two of radius 0, paint nothing; a circle inside of the other paints everything; circles of one radius paint a strip; radii below 0 are no matter, but for one radius of both,
which paints nothing then. -/
def radial_gradients : Bool :=
  radial? ⟨0, 0⟩ 10 ⟨0, 0⟩ 10 ⟨3, 4⟩ = none && radial? ⟨0, 0⟩ 0 ⟨50, 0⟩ 0 ⟨3, 4⟩ = none &&
  radial? ⟨0, 0⟩ 0 ⟨0, 0⟩ 100 ⟨30, 40⟩ = some (1 / 2) && radial? ⟨0, 0⟩ 0 ⟨0, 0⟩ 100 ⟨300, 400⟩ = some 5 &&
  radial? ⟨0, 0⟩ 5 ⟨10, 0⟩ 5 ⟨5, 0⟩ = some 1 && radial? ⟨0, 0⟩ 5 ⟨10, 0⟩ 5 ⟨5, 6⟩ = none && radial? ⟨0, 0⟩ (-5) ⟨10, 0⟩ (-5) ⟨5, 0⟩ = none && radial? ⟨0, 0⟩ 5 ⟨10, 0⟩ 5 ⟨5, 5⟩ = some (1 / 2) &&
  -- away from the origin: the greater of two numbers; the one of two with a radius above 0, on the way out and on the way in; one number alone, one whose radius is below 0, and none
  radial? ⟨10, 20⟩ 30 ⟨110, 70⟩ 80 ⟨93, 89⟩ = some (43 / 20) && radial? ⟨10, 20⟩ 10 ⟨40, 60⟩ 140 ⟨70, 100⟩ = some (1 / 2) && radial? ⟨40, 60⟩ 140 ⟨10, 20⟩ 10 ⟨70, 100⟩ = some (1 / 2) &&
  [⟨46, 68⟩, ⟨-10, 10⟩, ⟨0, 15⟩].map (radial? ⟨10, 20⟩ 10 ⟨40, 60⟩ 60) = [some (1 / 2), none, none] &&
  -- the point that all circles go through (docs/open-points.md)
  radial? ⟨0, 0⟩ 10 ⟨100, 0⟩ 20 ⟨-100, 0⟩ = none &&
  -- with r₀ = -2 and r₁ = -1 the radius is ω - 2, which the page works out, with the two radii the other way round (docs/spec-issues/opentype-negative-radii.md)
  radial? ⟨0, 0⟩ (-2) ⟨0, 0⟩ (-1) ⟨1, 0⟩ = some 3

#guard radial_gradients

/-- spec 064 FR5: a sweep gradient (`colr#sweep-gradients`) by the page's own examples: from 110° to 230° a point at 90° is below the line and one at 180° at 7/12 of it; from 210° to 110°
the line goes the other way round. Angles are in half turns here. With repeat or reflect, equal angles paint nothing (`colr#sweep-gradients/18`); with pad the first color is below them and
the last one from them on. -/
def sweep_gradients : Bool :=
  let at_ (start stop : Rat) (extend_ : Nat) (p : Point) : String := match sweep? ⟨0, 0⟩ start stop extend_ p with
    | some (.ok t) => toString t
    | some (.error isAfter) => if isAfter then "after" else "before"
    | none => "none"
  at_ (11 / 18) (23 / 18) 0 ⟨0, 1⟩ = "-1/6" && at_ (11 / 18) (23 / 18) 0 ⟨-1, 0⟩ = "7/12" && at_ (21 / 18) (11 / 18) 0 ⟨-1, 0⟩ = "3/10" &&
  at_ (11 / 18) (11 / 18) Extend.EXTEND_REPEAT ⟨-1, 0⟩ = "none" && at_ (11 / 18) (11 / 18) Extend.EXTEND_REFLECT ⟨-1, 0⟩ = "none" &&
  at_ (1 / 2) (1 / 2) 0 ⟨-1, 0⟩ = "after" && at_ (1 / 2) (1 / 2) 0 ⟨0, 1⟩ = "after" && at_ (1 / 2) (1 / 2) 0 ⟨1, 0⟩ = "before" &&
  [(⟨-5, 20⟩ : Point), ⟨15, 20⟩, ⟨10, 25⟩, ⟨10, 15⟩].map (({ stops := [(0, r), (1, b)] } : Line).swept ⟨10, 20⟩ (1 / 2) (1 / 2)) = [b, r, b, b] &&
  [(⟨10, 25⟩ : Point), ⟨10, 15⟩].map (({ stops := [(0, r), (1, b)] } : Line).swept ⟨10, 20⟩ 0 2) = [mix r b (1 / 4), mix r b (3 / 4)] &&
  -- an angle of the font has 1 added to it: 0 is 180°
  sweepAngle 0 = 1 && sweepAngle (-1) = 0

#guard sweep_gradients

/-- spec 064 FR5: gradients in fonts, each on the square: a line of the font in the order of its offsets (`colr#color-references-colorstop-and-colorline/23`), an ill-formed one that paints
nothing in each of the three kinds, and a stop with an entry that the palette has not, which makes the gradient nothing. -/
def gradients_in_fonts : Bool :=
  let redToBlue := line 0 [(0x4000, 2, 0x4000), (0, 0, 0x4000)]
  let of (paint : P) := paintedAt (font (colr [(1, .glyph 0 paint)])) 1 [(0, 50), (250, 50), (400, 50)]
  of (.linear redToBlue [0, 0, 500, 0, 0, 100]) = some (some [red, [128, 0, 128, 255], [51, 0, 204, 255]]) && of (.linear (line 1 [(0, 0, 0x4000), (0, 2, 0x4000)]) [0, 0, 500, 0, 0, 100]) = some (some [clear, clear, clear]) &&
  of (.radial (line 2 [(0, 0, 0x4000), (0, 2, 0x4000)]) [0, 0, 0, 0, 0, 500]) = some (some [clear, clear, clear]) &&
  of (.sweep (line 1 [(0, 0, 0x4000), (0, 2, 0x4000)]) [0, 0, 0, 0]) = some (some [clear, clear, clear]) &&
  of (.linear (line 0 [(0, 0, 0x4000), (0x4000, 99, 0x4000)]) [0, 0, 500, 0, 0, 100]) = some (some [clear, clear, clear])

#guard gradients_in_fonts

/-! ## Transforms, composites and bounds -/

/-- spec 064 FR5: transforms (`colr#transformations`): the square moved 200 to the right, and turned by 90° around the origin, which a rotation says in half turns
(`colr#formats-24-to-27-paintrotate-paintvarrotate-paintrotatearoundcenter-paintvarrotatearoundcenter`), and a matrix that is the same turn (`colr#transformations/34`). -/
def transforms : Bool :=
  let of (paint : P) (points : List (Rat × Rat)) := paintedAt (font (colr [(1, paint)])) 1 points
  of (.translate 200 0 (filled 0)) [(100, 50), (650, 50)] = some (some [clear, red]) && of (.rotate 0x2000 (filled 0)) [(-100, 100), (100, 100)] = some (some [red, clear]) &&
  of (.transform [0, 0x10000, -0x10000, 0, 0, 0] (filled 0)) [(-100, 100), (100, 100)] = some (some [red, clear]) &&
  -- a right angle is exact, and another one is computed to `digits` binary digits; a skew of 90° has no tangent
  (let t : Transform := { a := 2, b := 3, c := 5, d := 11, e := 7, f := 13 }
   t.inverse?.map (·.after t) = some {} && t.inverse?.map t.after = some {} && ({ a := 2, b := 3, c := 4, d := 6 } : Transform).inverse? = none) &&
  rotation (1 / 2) = { a := 0, b := 1, c := -1, d := 0 } && skew? (1 / 2) 0 = none && (skew? (1 / 4) 0).any fun m => (m.c + 1).abs < 1 / ((2 ^ 90 : Nat) : Rat)

#guard transforms

/-- spec 064 FR5: two paintings put together (`colr#format-32-paintcomposite`): the red square as the backdrop and the green one as the source. Source out punches the backdrop out where the
source is, as the page's own figure shows with an "A"; a mode that nobody knows clears both (`colr#format-32-paintcomposite/7`); lighten takes each component's greater one. -/
def composites : Bool :=
  let of (mode : Nat) := paintedAt (font (colr [(1, .composite mode (filled 1 (glyph := 2)) (filled 0))])) 1 across
  of CompositeMode.COMPOSITE_SRC_OUT = some (some [clear, clear, green, clear]) && of CompositeMode.COMPOSITE_DEST_OUT = some (some [red, clear, clear, clear]) &&
  of CompositeMode.COMPOSITE_XOR = some (some [red, clear, green, clear]) && of CompositeMode.COMPOSITE_SRC_OVER = some (some [red, green, green, clear]) &&
  of CompositeMode.COMPOSITE_DEST_OVER = some (some [red, red, green, clear]) && of 40 = some (some [clear, clear, clear, clear]) &&
  of CompositeMode.COMPOSITE_LIGHTEN = some (some [red, [255, 255, 0, 255], green, clear])

#guard composites

/-- spec 064 FR5: which paintings are bounded (`colr#metrics-and-boundedness-of-color-glyphs-using-version-1-formats`, `colr#format-32-paintcomposite`), and that nothing of a glyph that is not
is painted, also nothing of version 0, unless it has a clip box (`colr#metrics-and-boundedness-of-color-glyphs-using-version-1-formats/17,18`), outside of which nothing is drawn
(`colr#baseglyphlist-layerlist-and-cliplist/22`). -/
def bounds : Bool :=
  let (inside, everywhere) : Painting × Painting := (.clip 0 [] .nothing, .solid r)
  let modes (source backdrop : Painting) : List Bool := [0, 1, 7, 2, 8, 5, 6, 3, 13, 27, 28].map fun mode => (Painting.composite mode source backdrop).isBounded
  modes everywhere inside = [true, false, false, true, true, true, true, false, false, false, true] && modes inside everywhere = [true, true, true, false, false, true, true, false, false, false, true] &&
  (Painting.layers [inside, .moved {} inside]).isBounded && !(Painting.layers [inside, everywhere]).isBounded && (Painting.boxed (0, 0, 1, 1) everywhere).isBounded &&
  paintedAt (font (colr [(1, .solid 0)])) 1 [(50, 50)] = some (some [clear]) && paintedAt (font (colr [(1, .solid 0)] (old := [(1, [(0, 0)])]))) 1 [(50, 50)] = some (some [clear]) &&
  paintedAt (font (colr [(1, .solid 0)] (clips := [(1, 1, [0, 0, 100, 100])]))) 1 [(50, 50), (150, 50), (50, -1)] = some (some [red, clear, clear])

#guard bounds

/-! ## Each format, and what varies -/

/-- A number without what is lost of a tangent, a root or a power: to 2⁻⁴⁰. -/
def rounded (x : Rat) : Rat := ((x * 0x10000000000 + 1 / 2).floor : Rat) / 0x10000000000

/-- What is painted, as text with all of its numbers. -/
def textOf : Painting → String
  | .nothing => "nothing"
  | .layers all => s!"layers {all.attach.map fun ⟨p, _⟩ => textOf p}"
  | .solid c => s!"solid {bytesOf c} {c.alpha}"
  | .linear l p₀ p₁ p₂ => s!"linear {[p₀, p₁, p₂].map point} {line l}"
  | .radial l c₀ r₀ c₁ r₁ => s!"radial {point c₀} {r₀} {point c₁} {r₁} {line l}"
  | .sweep l center start stop => s!"sweep {point center} {start} {stop} {line l}"
  | .clip glyph outline inner => s!"clip {glyph} {outline.length} ({textOf inner})"
  | .moved t inner => s!"moved {[t.a, t.b, t.c, t.d, t.e, t.f].map rounded} ({textOf inner})"
  | .boxed box inner => s!"boxed {box} ({textOf inner})"
  | .composite mode source backdrop => s!"composite {mode} ({textOf source}) ({textOf backdrop})"
where
  point (p : Point) : Rat × Rat := (p.x, p.y)
  line (l : Line) : String := s!"line {l.extend_} {l.stops.map fun (offset, c) => (offset, bytesOf c, c.alpha)}"

/-- Deltas for some values at the other end of the axis: 1 for the first one, 2 for the second, and so on, and 101, 102 and 103 in the second data. -/
def deltas (count : Nat) : List UInt8 :=
  words [1] ++ long 16 ++ words [2] ++ long 26 ++ long (34 + count) ++ words [1, 1, 0, 0x4000, 0x4000] ++ words [count, 0, 1, 0] ++ ((List.range count).map fun k => UInt8.ofNat (k + 1)) ++
    words [3, 0, 1, 0] ++ [101, 102, 103]

/-- What a paint on the square is at an instance of a font with an axis. -/
def treeOf (paint : P) (place : Coordinates := #[0x4000]) (map : List UInt8 := []) (store : List UInt8 := deltas 20) : Option String := (do
    let f ← Font.ofFile (file (font (colr [(1, .glyph 0 paint)] (map := map) (deltas := store)) (own := varying)))
    let some (s, h) ← source? f place | return "no colors"
    let some g ← glyph? s h 1 | return "no color glyph"
    return textOf g.painting : Read String).toOption

/-- A paint of one of the formats 14 to 31: its numbers, where its deltas are if it varies, and then a solid. -/
def moving (format : Nat) (numbers : List Int) (base? : Option Nat := none) : P :=
  let fields := words numbers ++ (base?.map long).getD []
  .raw ([UInt8.ofNat format] ++ u24 (4 + fields.length) ++ fields ++ (P.solid 0).bytes)

/-- The same with a matrix, in the formats 12 and 13. -/
def affine (format : Nat) (matrix : List Int) (base? : Option Nat := none) : P :=
  let fields := (matrix.flatMap fun n => long (n % 0x100000000).toNat) ++ (base?.map long).getD []
  .raw ([UInt8.ofNat format] ++ u24 (7 + fields.length) ++ u24 7 ++ fields ++ (P.solid 0).bytes)

/-- A gradient of one of the formats 4 to 9, with what its line has for each stop: an offset, an entry, an alpha, and where its deltas are if it varies. -/
def gradient (format extend_ : Nat) (numbers : List Int) (stops : List (Int × Nat × Int × Option Nat)) (base? : Option Nat := none) : P :=
  let fields := words numbers ++ (base?.map long).getD []
  .raw ([UInt8.ofNat format] ++ u24 (4 + fields.length) ++ fields ++ [UInt8.ofNat extend_] ++ words [stops.length] ++
    stops.flatMap fun (offset, index, alpha, base?) => words [offset, index, alpha] ++ (base?.map long).getD [])

/-- spec 064 FR5: the transform of each format (`colr#formats-12-and-13-painttransform-paintvartransform` to
`colr#formats-28-to-31-paintskew-paintvarskew-paintskewaroundcenter-paintvarskewaroundcenter`): a matrix; 30 to the right and 20 down; half as wide and half as high again, around the
origin and around (100, 200); a turn by 90° around both; and a skew by 45° in x and in y, around both. A point that a transform is around stays where it is. -/
def moves_of_paints : Bool :=
  let inner := "solid [255, 0, 0, 255] 1"
  let all : List (P × List Rat) := [
    (affine 12 [0x8000, 0x10000, -0x10000, 0x18000, 0x50000, -0x60000], [1 / 2, 1, -1, 3 / 2, 5, -6]), (moving 14 [30, -20], [1, 0, 0, 1, 30, -20]),
    (moving 16 [0x2000, 0x6000], [1 / 2, 0, 0, 3 / 2, 0, 0]), (moving 18 [0x2000, 0x6000, 100, 200], [1 / 2, 0, 0, 3 / 2, 50, -100]),
    (moving 20 [0x2000], [1 / 2, 0, 0, 1 / 2, 0, 0]), (moving 22 [0x2000, 100, 200], [1 / 2, 0, 0, 1 / 2, 50, 100]),
    (moving 24 [0x2000], [0, 1, -1, 0, 0, 0]), (moving 26 [0x2000, 100, 200], [0, 1, -1, 0, 300, 100]),
    (moving 28 [0x1000, 0], [1, 0, -1, 1, 0, 0]), (moving 28 [0, 0x1000], [1, 1, 0, 1, 0, 0]),
    (moving 30 [0x1000, 0, 100, 200], [1, 0, -1, 1, 200, 0]), (moving 30 [0, 0x1000, 100, 200], [1, 1, 0, 1, 0, -100])]
  all.all fun (paint, matrix) => treeOf paint = some s!"clip 0 1 (moved {matrix} ({inner}))"

#guard moves_of_paints

/-- spec 064 FR5: the numbers of each gradient (`colr#formats-4-and-5-paintlineargradient-paintvarlineargradient`, `colr#formats-6-and-7-paintradialgradient-paintvarradialgradient`,
`colr#formats-8-and-9-paintsweepgradient-paintvarsweepgradient`), and a solid with its alpha. -/
def numbers_of_gradients : Bool :=
  let stops := [((0 : Int), 0, (0x4000 : Int), none), (0x2000, 1, 0x2000, none)]
  let line := "line 1 [(0, ([255, 0, 0, 255], 1)), (1/2, ([0, 128, 0, 128], 1/2))]"
  treeOf (gradient 4 1 [1, 2, 3, 4, 5, 7] stops) = some s!"clip 0 1 (linear [(1, 2), (3, 4), (5, 7)] {line})" &&
  treeOf (gradient 6 1 [1, 2, 3, 4, 5, 6] stops) = some s!"clip 0 1 (radial (1, 2) 3 (4, 5) 6 {line})" &&
  treeOf (gradient 8 1 [1, 2, 0x1000, -0x2000] stops) = some s!"clip 0 1 (sweep (1, 2) 5/4 1/2 {line})" &&
  treeOf (.solid 0 0x1000) = some "clip 0 1 (solid [64, 0, 0, 64] 1/4)"

#guard numbers_of_gradients

/-- spec 064 FR5, FR3: at the other end of the axis each number of a paint that varies has its own delta (`colr#colr-table-and-opentype-font-variations`), the next one of the store for the next
number, in the unit of the number: the paint is that of the format before it with the numbers that come out. At the default it is that of the format before it with its own numbers. -/
def paints_of_an_instance : Bool :=
  let shifted (numbers : List Int) (first : Nat) : List Int := numbers.zipIdx.map fun (n, k) => n + first + k + 1
  let moves : List (Nat × List Int) := [(14, [30, -20]), (16, [0x2000, 0x6000]), (18, [0x2000, 0x6000, 100, 200]), (20, [0x2000]), (22, [0x2000, 100, 200]), (24, [0x1800]), (26, [0x1800, 100, 200]),
    (28, [0x1000, 0x800]), (30, [0x1000, 0x800, 100, 200])]
  let stops (bases? : Option (Nat × Nat)) (by_ : List Int) : List (Int × Nat × Int × Option Nat) :=
    [(by_.getD 0 0, 0, 0x1000 + by_.getD 1 0, bases?.map (·.1)), (0x2000 + by_.getD 2 0, 1, 0x2000 + by_.getD 3 0, bases?.map (·.2))]
  let gradients : List (Nat × List Int) := [(4, [1, 2, 3, 4, 5, 9]), (6, [1, 2, 3, 4, 5, 6]), (8, [1, 2, 0x1000, 0x2000])]
  [0, 5].all (fun first =>
    (moves.all fun (format, numbers) => treeOf (moving (format + 1) numbers (some first)) = treeOf (moving format (shifted numbers first)) && treeOf (moving (format + 1) numbers (some first)) ≠ treeOf (moving format numbers) &&
      treeOf (moving (format + 1) numbers (some first)) #[0] = treeOf (moving format numbers)) &&
    (let matrix : List Int := [0x8000, 0x10000, -0x10000, 0x18000, 0x50000, -0x60000]
     treeOf (affine 13 matrix (some first)) = treeOf (affine 12 (matrix.zipIdx.map fun (n, k) => n + first + k + 1)) && treeOf (affine 13 matrix (some first)) #[0] = treeOf (affine 12 matrix)) &&
    (gradients.all fun (format, numbers) =>
      -- the stops have the deltas 11 and 12, and 13 and 14
      treeOf (gradient (format + 1) 2 numbers (stops (some (10, 12)) []) (some first)) = treeOf (gradient format 2 (shifted numbers first) (stops none [11, 12, 13, 14])) &&
      treeOf (gradient (format + 1) 2 numbers (stops (some (10, 12)) []) (some first)) #[0] = treeOf (gradient format 2 numbers (stops none []))) &&
    treeOf (.raw ([3] ++ words [0, 0x1000] ++ long first)) = treeOf (.solid 0 (0x1001 + first)))

#guard paints_of_an_instance

/-- A map from values to rows of the first data of a store, of one byte each, and one whose numbers have four bytes, of which two are for the row. -/
def rowsOf (rows : List Nat) : List UInt8 := [0, 0x07] ++ words [rows.length] ++ rows.map UInt8.ofNat
def longRowsOf (rows : List Nat) : List UInt8 := [0, 0x3F] ++ words [rows.length] ++ rows.flatMap long

/-- spec 064 FR5, FR3: where the delta of a value is (`colr#colr-table-and-opentype-font-variations/19,20,24`): in the row that the map has for its number, the last one of the map for a number beyond
it, and none for 0xFFFFFFFF as the first number, for a number after 0xFFFFFFFF, for the row 0xFFFF of the data 0xFFFF, and in a font without a store. -/
def rows_of_deltas : Bool :=
  let at_ (by_ : List Int) := treeOf (moving 22 [0x2000 + by_.getD 0 0, 100 + by_.getD 1 0, 200 + by_.getD 2 0])
  let of (base : Nat) (map : List UInt8 := []) (store : List UInt8 := deltas 20) := treeOf (moving 23 [0x2000, 100, 200] (some base)) (map := map) (store := store)
  of 0 = at_ [1, 2, 3] && of 0 (rowsOf [9, 4, 6, 2]) = at_ [10, 5, 7] && of 1 (rowsOf [9, 4, 6, 2]) = at_ [5, 7, 3] && of 2 (rowsOf [9, 4, 6, 2]) = at_ [7, 3, 3] && of 77 (rowsOf [9, 4, 6, 2]) = at_ [3, 3, 3] &&
  of 0xFFFFFFFF = at_ [] && of 0xFFFFFFFF (rowsOf [9, 4, 6, 2]) = at_ [] && of 0xFFFFFFFE (rowsOf [9, 4, 6, 2]) = at_ [3, 3, 0] && of 0 (longRowsOf [0xFFFFFFFF, 1, 2]) = at_ [0, 2, 3] &&
  of 0 (longRowsOf [0xFFFF, 1, 2]) = at_ [0, 2, 3] && of 0 [] [] = at_ [] && of 3 (rowsOf [9, 4]) [] = at_ [] &&
  -- the second data: with the number itself, and by a map
  of 0x10000 = at_ [101, 102, 103] && of 0 (longRowsOf [0x10002, 0, 0x10000]) = at_ [103, 1, 101]

#guard rows_of_deltas

/-- spec 064 FR5, FR3: a clip box that varies (`colr#baseglyphlist-layerlist-and-cliplist`): halfway to the end of the axis its edges are moved by 1/2, 1, 3/2 and 2, and then rounded outwards, so that
a point left of 0 is outside and one at 102 inside. -/
def boxes_of_an_instance : Bool :=
  let box (numbers : List Int) (place : Coordinates) := (do
    let f ← Font.ofFile (file (font (colr [(1, .solid 0)] (clips := [(0, 0, [9, 9, 9, 9]), (1, 2, numbers)]) (deltas := deltas 20)) (own := varying)))
    let some (s, h) ← source? f place | return none
    return (← glyph? s h 1).bind (·.box?) : Read (Option (Rat × Rat × Rat × Rat))).toOption
  box [0, 0, 100, 100, 0] #[0x2000] = some (some (0, 1, 102, 102)) && box [0, 0, 100, 100, 1] #[0x2000] = some (some (1, 1, 102, 103)) && box [0, 0, 100, 100, 0] #[0x4000] = some (some (1, 2, 103, 104)) && box [0, 0, 100, 100, 0] #[0] = some (some (0, 0, 100, 100)) &&
  box [-5, -6, 100, 101] #[0x4000] = some (some (-5, -6, 100, 101))

#guard boxes_of_an_instance

/-! ## Modes -/

/-- spec 064 FR5: the operators of Porter and Duff with a source of ¾ alpha and a backdrop of ¼ (Compositing and Blending, 9.1): how much red of the source and green of the backdrop there is, and
the alpha of both. -/
def operators_of_alpha : Bool :=
  let of (mode : Nat) := let c := composite mode ⟨3 / 4, 0, 0, 3 / 4⟩ ⟨0, 1 / 4, 0, 1 / 4⟩; (c.red, c.green, c.alpha)
  of CompositeMode.COMPOSITE_CLEAR = (0, 0, 0) && of CompositeMode.COMPOSITE_SRC = (3 / 4, 0, 3 / 4) && of CompositeMode.COMPOSITE_DEST = (0, 1 / 4, 1 / 4) &&
  of CompositeMode.COMPOSITE_SRC_OVER = (3 / 4, 1 / 16, 13 / 16) && of CompositeMode.COMPOSITE_DEST_OVER = (9 / 16, 1 / 4, 13 / 16) && of CompositeMode.COMPOSITE_SRC_IN = (3 / 16, 0, 3 / 16) &&
  of CompositeMode.COMPOSITE_DEST_IN = (0, 3 / 16, 3 / 16) && of CompositeMode.COMPOSITE_SRC_OUT = (9 / 16, 0, 9 / 16) && of CompositeMode.COMPOSITE_DEST_OUT = (0, 1 / 16, 1 / 16) &&
  of CompositeMode.COMPOSITE_SRC_ATOP = (3 / 16, 1 / 16, 1 / 4) && of CompositeMode.COMPOSITE_DEST_ATOP = (9 / 16, 3 / 16, 3 / 4) && of CompositeMode.COMPOSITE_XOR = (9 / 16, 1 / 16, 5 / 8) &&
  of CompositeMode.COMPOSITE_PLUS = (3 / 4, 1 / 4, 1) && composite CompositeMode.COMPOSITE_PLUS r ⟨1 / 2, 0, 0, 1 / 2⟩ = r &&
  over ⟨3 / 4, 0, 0, 3 / 4⟩ ⟨0, 1 / 4, 0, 1 / 4⟩ = ⟨3 / 4, 1 / 16, 0, 13 / 16⟩

#guard operators_of_alpha

/-- spec 064 FR5: the modes that mix each component by itself (Compositing and Blending, 10.1), on both sides of each of their limits, of a backdrop and a source without alpha; and the
formula around them with ½ alpha in both: (1 - αb) Cs + αb B(Cb, Cs), over the backdrop. -/
def modes_of_components : Bool :=
  let of (mode : Nat) (pairs : List (Rat × Rat)) : List Rat := pairs.map fun (b, s) => (composite mode ⟨s, 0, 0, 1⟩ ⟨b, 0, 0, 1⟩).red
  of CompositeMode.COMPOSITE_MULTIPLY [(1 / 4, 4 / 5)] = [1 / 5] && of CompositeMode.COMPOSITE_SCREEN [(1 / 4, 4 / 5)] = [17 / 20] &&
  of CompositeMode.COMPOSITE_OVERLAY [(1 / 4, 4 / 5), (1 / 2, 4 / 5), (3 / 4, 1 / 5)] = [2 / 5, 4 / 5, 3 / 5] && of CompositeMode.COMPOSITE_DARKEN [(1 / 4, 4 / 5), (4 / 5, 1 / 4)] = [1 / 4, 1 / 4] &&
  of CompositeMode.COMPOSITE_LIGHTEN [(1 / 4, 4 / 5), (4 / 5, 1 / 4)] = [4 / 5, 4 / 5] && of CompositeMode.COMPOSITE_COLOR_DODGE [(1 / 4, 1 / 2), (0, 1), (1 / 4, 1), (3 / 4, 1 / 2)] = [1 / 2, 0, 1, 1] &&
  of CompositeMode.COMPOSITE_COLOR_BURN [(3 / 4, 1 / 2), (1, 0), (1 / 4, 0), (1 / 4, 1 / 2)] = [1 / 2, 1, 0, 0] &&
  of CompositeMode.COMPOSITE_HARD_LIGHT [(1 / 4, 1 / 5), (1 / 4, 2 / 5), (1 / 4, 4 / 5)] = [1 / 10, 1 / 5, 7 / 10] &&
  (of CompositeMode.COMPOSITE_SOFT_LIGHT [(1 / 2, 1 / 4), (1 / 2, 2 / 5), (1 / 8, 3 / 4), (6 / 25, 3 / 4), (1 / 4, 3 / 4), (121 / 400, 3 / 4), (9 / 25, 3 / 4), (9 / 16, 3 / 4)]).map rounded =
    [3 / 8, 9 / 20, 15 / 64, 5703 / 15625, 3 / 8, 341 / 800, 12 / 25, 21 / 32].map rounded &&
  of CompositeMode.COMPOSITE_DIFFERENCE [(1 / 4, 4 / 5), (4 / 5, 1 / 4)] = [11 / 20, 11 / 20] && of CompositeMode.COMPOSITE_EXCLUSION [(1 / 4, 4 / 5)] = [13 / 20] &&
  composite CompositeMode.COMPOSITE_MULTIPLY ⟨2 / 5, 1 / 2, 1 / 10, 1 / 2⟩ ⟨1 / 8, 1 / 4, 1 / 2, 1 / 2⟩ = ⟨5 / 16, 1 / 2, 7 / 20, 3 / 4⟩

#guard modes_of_components

/-- spec 064 FR5: the modes that mix all components together (Compositing and Blending, 10.2): gray and red, with a light that is too much for it; dark gray and green, with too little; and two
colors with a hue of their own. -/
def modes_of_hues : Bool :=
  let of (mode : Nat) (b s : Rgb) : Rgb := let c := composite mode ⟨s.1, s.2.1, s.2.2, 1⟩ ⟨b.1, b.2.1, b.2.2, 1⟩; (c.red, c.green, c.blue)
  let (gray, red) : Rgb × Rgb := ((1 / 2, 1 / 2, 1 / 2), (1, 0, 0))
  let (b, s) : Rgb × Rgb := ((1 / 2, 1 / 4, 1 / 4), (0, 1 / 2, 1))
  of CompositeMode.COMPOSITE_HSL_HUE gray red = gray && of CompositeMode.COMPOSITE_HSL_SATURATION gray red = gray && of CompositeMode.COMPOSITE_HSL_COLOR gray red = (1, 2 / 7, 2 / 7) &&
  of CompositeMode.COMPOSITE_HSL_LUMINOSITY gray red = (3 / 10, 3 / 10, 3 / 10) && of CompositeMode.COMPOSITE_HSL_COLOR (1 / 10, 1 / 10, 1 / 10) (0, 1, 0) = (0, 10 / 59, 0) &&
  of CompositeMode.COMPOSITE_HSL_HUE b s = (179 / 800, 279 / 800, 379 / 800) && of CompositeMode.COMPOSITE_HSL_SATURATION b s = (1, 1 / 28, 1 / 28) &&
  of CompositeMode.COMPOSITE_HSL_LUMINOSITY b s = (29 / 50, 33 / 100, 33 / 100) &&
  [(1 / 4, 1 / 2, 3 / 4), (1 / 2, 1 / 4, 3 / 4), (3 / 4, 1 / 2, 1 / 4)].map least = ([1 / 4, 1 / 4, 1 / 4] : List Rat) &&
  [(1 / 4, 1 / 2, 3 / 4), (1 / 4, 3 / 4, 1 / 2), (3 / 4, 1 / 4, 1 / 2)].map most = ([3 / 4, 3 / 4, 3 / 4] : List Rat) && setSat b 1 = (1, 0, 0)

#guard modes_of_hues

/-! ## Numbers that are no fractions -/

/-- spec 064 FR5: angles in half turns, against the clock: in each quarter, for a right angle without any error, and for 60° to more than 90 binary digits; and roots. -/
def angles_and_roots : Bool :=
  let near (x y : Rat) : Bool := (x - y).abs < 1 / ((2 ^ 90 : Nat) : Rat)
  [((1 : Rat), (0 : Rat)), (0, 1), (-1, 0), (0, -1), (0, 0), (0, 1 / 2), (0, -1 / 2)].map (fun (x, y) => angleOf x y) = ([0, 1 / 2, 1, 3 / 2, 0, 1 / 2, 3 / 2] : List Rat) &&
  ([((1, 1), (1 / 4 : Rat)), ((-1, 1), 3 / 4), ((-1, -1), 5 / 4), ((1, -1), 7 / 4)].all fun ((x, y), angle) => near (angleOf x y) angle) &&
  ([0, 1 / 2, 1, 3 / 2, 2, 5 / 2, -1 / 2] : List Rat).map cosSin = [(1, 0), (0, 1), (-1, 0), (0, -1), (1, 0), (0, 1), (0, -1)] &&
  ([(1 / 3 : Rat), 7 / 3, -5 / 3].all fun angle => let (cos, sin) := cosSin angle; near cos (1 / 2) && near (sin * sin) (3 / 4) && sin > 0) && near (root 2 * root 2) 2 && root 0 = 0

#guard angles_and_roots

/-- spec 064 FR5: the transfer function of sRGB (CSS Color 4, "sRGB") both ways: below its limit a line, and above it a power; what a client gets is what the palette has, without alpha. -/
def transfer_of_srgb : Bool :=
  light (4 / 100) = 4 / 1292 && light (4045 / 100000) = 4045 / 1292000 && encoded (2 / 1000) = 2584 / 100000 && encoded (31308 / 10000000) = 31308 * 323 / 250000000 &&
  (let above : Rat := 31308001 / 10000000000; encoded above ≠ above * 323 / 25) && (let above : Rat := 40450001 / 1000000000; light above ≠ above * 25 / 323) &&
  -- ((½ + 0.055) / 1.055)^2.4, by its fifth power: a twelfth power of the base
  (let (y, base) := (light (1 / 2), ((1 / 2 + 55 / 1000) / (1055 / 1000) : Rat)); (y ^ 5 - base ^ 12).abs < 1 / ((2 ^ 90 : Nat) : Rat)) &&
  ([(200, 0, 7, 255), (1, 99, 255, 128), (10, 11, 12, 3)].all fun (red, green, blue, alpha) =>
    let (x, y, z, a) := (Color.of red green blue alpha).toSrgb
    [x, y, z, a].map rounded = [red, green, blue, alpha].map fun (n : Nat) => rounded ((n : Rat) / 255)) && Color.clear.toSrgb = (0, 0, 0, 0)

#guard transfer_of_srgb

/-! ## The graph -/

/-- spec 064 FR5: what is wrong with a paint makes that paint nothing, and the rest is painted (`colr#color-glyphs-as-a-directed-acyclic-graph/28,37,38,40`): a glyph that paints itself, a layer that
has itself among its layers, a format that nobody knows, a glyph without a paint, an offset beyond the table, layers beyond the list, and the glyph of another one that `COLR` has not.
Beside each, the red square is painted. -/
def paints_that_are_wrong : Bool :=
  let beside (wrong : P) (layers : List P := []) : Option (Option (List (List Int))) :=
    paintedAt (font (colr [(1, .composite CompositeMode.COMPOSITE_SRC_OVER wrong (filled 0))] layers)) 1 [(50, 50), (550, 50)]
  let fine := some (some [red, clear])
  beside (.colrGlyph 1) = fine && beside (.layers 2 0) [filled 2 (glyph := 2), .layers 2 0] = some (some [red, blue]) && beside (.raw [99, 0, 0, 0, 0, 0]) = fine &&
  beside (.raw [10, 0, 0, 0, 0, 0]) = fine && beside (.raw [10, 0xFF, 0xFF, 0xFF, 0, 0]) = fine && beside (.raw [12, 0, 0, 7, 0xFF, 0xFF, 0xFF]) = fine &&
  beside (.layers 3 0) [filled 2 (glyph := 2)] = fine && beside (.layers 2 1) [filled 2 (glyph := 2), filled 2 (glyph := 2)] = fine && beside (.colrGlyph 2) = fine

#guard paints_that_are_wrong

/-- spec 064 FR5: a glyph beyond `numGlyphs` of `maxp` is none, also where `loca` has one (`colr#format-10-paintglyph/4`, `colr#baseglyph-and-layer-records/12`): in a paint and in a layer. -/
def glyphs_beyond_the_last : Bool :=
  let more : Tables := (plain.without "glyf").without "loca" ++ outlines [square, [], moved 0, square]
  let of (table : List UInt8) := paintedAt (font table (own := more)) 1 [(50, 50), (550, 50)]
  of (colr [(1, filled 0 (glyph := 3))]) = some (some [clear, clear]) && of (colr [(1, filled 0 (glyph := 2))]) = some (some [clear, red]) &&
  of (colr [] (old := [(1, [(3, 0), (2, 1)])])) = some (some [clear, green])

#guard glyphs_beyond_the_last

/-- spec 064 FR5: a box holds its edges, and nothing beyond them on any side. -/
def edges_of_boxes : Bool :=
  let p : Painting := .boxed (-10, 20, 30, 50) (.solid r)
  [(-10, 20), (30, 50), (0, 30), (-11, 30), (31, 30), (0, 19), (0, 51)].map (fun (x, y) => p.color 1 ⟨x, y⟩ = r) = [true, true, true, false, false, false, false] &&
  [(-10, 20), (30, 50), (0, 30), (-11, 30), (31, 30), (0, 19), (0, 51)].map (fun (x, y) => ({ painting := .solid r, box? := some (-10, 20, 30, 50) } : ColorGlyph).color 1 ⟨x, y⟩ = r) =
    [true, true, true, false, false, false, false]

#guard edges_of_boxes

/-- spec 064 FR5: the outline of a paint is in the design grid, with y upwards, and a point of the curve between two that are not on it is halfway. -/
def outlines_upwards : Bool :=
  let o : Outline Rat := { points := #[{ x := 0, y := 0, kind := .on }, { x := 0, y := 100, kind := .quadratic }, { x := 60, y := 140, kind := .quadratic }, { x := 60, y := 0, kind := .on }], ends := #[3] }
  (o.pathBy Outline.upwards).toOption = some [{ start := ⟨0, 0⟩, segments := [.quad ⟨0, 100⟩ ⟨30, 120⟩, .quad ⟨60, 140⟩ ⟨60, 0⟩], closed := true }]

#guard outlines_upwards

/-- spec 064 FR5: without a choice of the client a glyph has the first palette, and black for the color of the text. -/
def choices_of_nobody : Bool :=
  let of (paint : P) := (do
    let f ← Font.ofFile (file (font (colr [(1, paint)]) [colors, colors.reverse]))
    let some (s, h) ← source? f #[] | return none
    return (← glyph? s h 1).map fun g => bytesOf (g.color 2 ⟨50, 50⟩) : Read (Option (List Int))).toOption
  of (filled 0) = some (some red) && of (filled 0xFFFF) = some (some [0, 0, 0, 255])

#guard choices_of_nobody

/-- spec 064 FR5: the glyph of another one is cut to the box of that one, as HarfBuzz and skrifa do (`colr#format-11-paintcolrglyph`, `docs/open-points.md`): glyph 2 is red in the box from
(0, 0) to (200, 200), and glyph 1 paints glyph 2. -/
def glyphs_in_boxes : Bool :=
  let table := colr [(1, .colrGlyph 2), (2, .solid 0)] (clips := [(2, 2, [0, 0, 200, 200])])
  paintedAt (font table) 1 [(100, 100), (300, 300)] = some (some [red, clear]) && paintedAt (font table) 2 [(100, 100), (300, 300)] = some (some [red, clear])

#guard glyphs_in_boxes

/-- spec 064 FR5, FR10: the limits of this library (spec 064, Annex G): layers that each have the next two, forty deep, are more paints than it takes, and so are a hundred paints inside of
each other. -/
def limits_of_graphs : Bool :=
  let why (table : List UInt8) (most : Nat := 100000) : Option Fault := match (do
      let f ← Font.ofFile (file (font table))
      let some (s, h) ← source? f #[] | return ()
      let _ ← glyph? { s with mostPaints := most } h 1 : Read Unit) with
    | .error why => some why
    | .ok _ => none
  let chain (count : Nat) : P := (List.range count).foldl (fun inner _ => .translate 1 0 inner) (filled 0)
  let twice := (List.range 40).map (fun k => P.layers 2 (k + 1)) ++ [filled 0, filled 0]
  -- the two paints of the square are levels too
  why (colr [(1, chain 98)]) = none && why (colr [(1, chain 99)]) = some (.limit "paints inside of each other") &&
  why (colr [(1, chain 1)]) 3 = none && why (colr [(1, chain 1)]) 2 = some (.limit "paints of a color glyph") && why (colr [(1, .layers 1 0)] twice) = some (.limit "paints of a color glyph") && why (colr [(1, .layers 1 0)] (twice.drop 25)) = none

#guard limits_of_graphs

/-! ## Documents of `SVG ` -/

/-- The bytes of some text in UTF-8. -/
def utf8 (text : String) : List UInt8 := text.toUTF8.data.toList

/-- The same in gzip, with deflate's block without compression. -/
def gzipped (text : String) : List UInt8 :=
  let data := utf8 text
  let four (n : Nat) : List UInt8 := [n % 0x100, n / 0x100 % 0x100, n / 0x10000 % 0x100, n / 0x1000000 % 0x100].map UInt8.ofNat
  [0x1F, 0x8B, 0x08, 0, 0, 0, 0, 0, 0, 0xFF, 1] ++ [data.length % 0x100, data.length / 0x100, (0xFFFF - data.length) % 0x100, (0xFFFF - data.length) / 0x100].map UInt8.ofNat ++ data ++
    four (Compression.Crc32.of ⟨data.toArray⟩).toNat ++ four data.length

/-- `SVG ` with records, each for some glyphs and one of some documents. -/
def svg (records : List (Nat × Nat × Nat)) (documents : List (List UInt8)) : List UInt8 :=
  let start := 2 + 12 * records.length
  let place (k : Nat) : Nat := start + ((documents.take k).map List.length).foldl (· + ·) 0
  words [0] ++ long 10 ++ long 0 ++ words [records.length] ++ (records.flatMap fun (first, last, k) => words [first, last] ++ long (place k) ++ long ((documents.getD k []).length)) ++ documents.flatten

/-- The document of a glyph, as text. -/
def documentOf (table : List UInt8) (glyph : Nat) : Option (Option String) :=
  (do return (← Svg.drawing? (← Font.ofFile (file (plain ++ [("SVG ", table)]))) glyph).map (·.document) : Read _).toOption

/-- spec 064 FR5: the documents of the page's own first example (`svg#svg-table-formats`, `svg#glyph-identifiers`): five records, of which two have one document, for glyphs 1 to 19.
A document can be in gzip with deflate, and is text in UTF-8 (`svg#document-encoding-and-format`). -/
def documents_of_glyphs : Bool :=
  let (one, two, three, four) := ("<svg id=\"glyph1\"/>", "<svg><g id=\"glyph2\"/><g id=\"glyph13\"/><g id=\"glyph14\"/></svg>", "<svg id=\"glyph3\"/>", "<svg/>")
  let table := svg [(1, 1, 0), (2, 2, 1), (3, 12, 2), (13, 14, 1), (15, 19, 3)] [utf8 one, utf8 two, gzipped three, utf8 four]
  ([0, 1, 2, 3, 12, 13, 14, 15, 19, 20].map (documentOf table) == [none, some one, some two, some three, some three, some two, some two, some four, some four, none].map some) &&
  -- not UTF-8, and in gzip whose data are broken: no document can be read then
  documentOf (svg [(1, 1, 0)] [[0x3C, 0xFF, 0x3E]]) 1 = none && documentOf (svg [(1, 1, 0)] [(gzipped one).take 20]) 1 = none &&
  -- text whose first byte is that of a file in gzip
  documentOf (svg [(1, 1, 0)] [[0x1F, 0x3C]]) 1 = some (some "\x1F<")

#guard documents_of_glyphs

/-- spec 064 FR5: the palette for a background by the types of `CPAL` (`svg#color-palettes`): a table of version 1 whose second palette is for a dark one, and one of version 0, which says
nothing of its palettes. -/
def palettes_for_backgrounds : Bool :=
  let typed : List UInt8 := words [1, 1, 2, 2] ++ long 28 ++ words [0, 1] ++ long 36 ++ long 0 ++ long 0 ++ [3, 2, 1, 4, 7, 6, 5, 8] ++ long 1 ++ long 2
  let of (table : List UInt8) (isDark? : Option Bool) := (do
    let f ← Font.ofFile (file (plain ++ [("CPAL", table)]))
    let some (_, c) ← f.known? (.of "CPAL") Cpal.Header.read | return none
    c.palette? (Svg.defaultPalette (← c.types) isDark?) : Read (Option (Array (Nat × Nat × Nat × Nat)))).toOption
  ([none, some false, some true].map (of typed) == [(1, 2, 3, 4), (1, 2, 3, 4), (5, 6, 7, 8)].map fun c => some (some #[c])) &&
  of (cpal [[(9, 8, 7, 6)], [(1, 1, 1, 1)]]) (some true) = some (some #[(9, 8, 7, 6)])

#guard palettes_for_backgrounds

/-- spec 064 FR5: a glyph with a document is drawn from it, and any other one as without the table (`svg#glyph-semantics-and-text-layout-processing`, `svg#svg-table-formats`). -/
def glyphs_with_documents : Bool :=
  let drawn (glyph : Nat) := (do Svg.drawing? (← Font.ofFile (file (plain ++ [("SVG ", svg [(1, 2, 0)] [utf8 "<svg/>"])]))) glyph : Read _).toOption
  [0, 1, 2, 3].map (fun glyph => (drawn glyph).map (·.map (·.element))) = [some none, some (some "glyph1"), some (some "glyph2"), some none] &&
  -- the em square as the viewport, and y upwards on the design grid
  (drawn 1).any (fun d => d.any fun d => d.viewport = (1000, 1000) && d.toDesign.apply ⟨100, 430⟩ = ⟨100, -430⟩ && d.ignoredOfRoot = ["clip", "overflow"]) &&
  ((do Svg.drawing? (← Font.ofFile (file plain)) 1 : Read _).toOption.any Option.isNone)

#guard glyphs_with_documents

/-- spec 064 FR5: the names that the page gives (`svg#glyph-identifiers`, `svg#color-palettes`): the element of a glyph, the properties of a palette's colors, and the palette
that is used when nobody says one: the first, or the first one that is for the background. Colors of a system and `rgba()` are none (`svg#colors/3,5`). -/
def names_of_documents : Bool :=
  Svg.idOf 7 = "glyph7" && Svg.idOf 0 = "glyph0" && Svg.colorNames 3 = ["--color0", "--color1", "--color2"] &&
  Svg.defaultPalette [0, 2, 1] none = 0 && Svg.defaultPalette [0, 2, 1] (some true) = 1 && Svg.defaultPalette [0, 2, 1] (some false) = 2 && Svg.defaultPalette [0, 0] (some true) = 0 &&
  Svg.defaultPalette [0, 6] (some true) = 1 && Svg.defaultPalette [0, 5] (some false) = 1 &&
  Svg.customProperties #[(255, 187, 0, 128)] = [("--color0", (255, 187, 0), 128 / 255)] &&
  Svg.properties ((0, 0, 0), 1) #[(255, 187, 0, 255), (1, 2, 3, 0)] = [("color", (0, 0, 0), 1), ("--color0", (255, 187, 0), 1), ("--color1", (1, 2, 3), 0)] &&
  ["#ffbb00", "rgb(255,187,0)", "darkblue", "currentColor"].all Svg.isSupportedColor && !["ButtonFace", "windowtext", "rgba(255,187,0,0.5)"].any Svg.isSupportedColor

#guard names_of_documents

end Fonts.Colr.Test
