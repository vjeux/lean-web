import Raster.Skia.Dash
import Raster.Skia.Rectangle

/-!
# Drawing on a bitmap

`SkCanvas`, `SkBitmapDevice` and `skcpu::Draw` (`src/core/SkCanvas.cpp`, `src/core/SkBitmapDevice.cpp`, `src/core/SkDraw.cpp`): what
Skia draws on a bitmap of some size for a path, a rectangle or a line, filled or with a pen. Each has its own way there.

The coordinates of the scan converter end at 8191, so a larger bitmap is drawn in tiles, each with the shape moved to where the
tile begins.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkBitmapDevice.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkCanvas.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkDraw.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkStrokeRec.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkM44.cpp>
-/

namespace Raster.Skia

/-- A piece somewhere else. -/
def Blit.translate (dx dy : Int) : Blit → Blit
  | .row x y width => .row (x + dx) (y + dy) width
  | .runs x y alphas => .runs (x + dx) (y + dy) alphas
  | .two x y a b => .two (x + dx) (y + dy) a b
  | .below x y a b => .below (x + dx) (y + dy) a b
  | .column x y height alpha => .column (x + dx) (y + dy) height alpha
  | .rect x y width height => .rect (x + dx) (y + dy) width height
  | .antiRect x y width height a b => .antiRect (x + dx) (y + dy) width height a b
  | .mask bounds clip alphas => .mask (bounds.translate dx dy) (clip.translate dx dy) alphas

/-- The side of a tile. -/
def tileSide : Nat := 8191

/-- `SkDrawTiler`: the parts of an area in which something with these bounds is drawn, each with the corner that its coordinates
count from. An area that is small enough is one part, and counts from its own corner. -/
def tiles (area bounds : IRect) : List (IRect × Int × Int) :=
  let isSmall (r : IRect) : Bool := r.right ≤ tileSide && r.bottom ≤ tileSide
  let part := bounds.inter area
  if isSmall area then [(area, 0, 0)]
  else if part.isEmpty then []
  else if isSmall part then [(area, 0, 0)]
  else
    let corners (first size : Int) : List Int :=
      (List.range ((size.toNat + tileSide - 1) / tileSide)).map fun (i : Nat) => first + i * tileSide
    (corners part.top part.height).flatMap fun y => (corners part.left part.width).map fun x =>
      (area.inter ⟨x, y, x + tileSide, y + tileSide⟩, x, y)

/-- What a device is asked to draw at once. -/
structure Coat where
  blits : Array Blit
  /-- How much of the alpha of its color it takes, of 256. -/
  part : Nat := 256
  /-- The alpha of its color. -/
  alpha : UInt8 := 255
  /-- Whether it takes away what is there and draws nothing: the blend mode `clear`. -/
  clears : Bool := false
deriving Inhabited

/-- How something is drawn: filled, or with a pen and its dashes. -/
inductive Style where
  | fill
  | stroke (pen : Pen) (dashes : Option Dashes := none)
deriving Inhabited, Repr

/-- `SkStrokeRec::GetInflationRadius`: how far what is drawn can be from the shape. -/
def Style.reach : Style → Float32
  | .fill => 0
  | .stroke pen _ =>
    if pen.width == 0 then 1
    else
      let most := if pen.join == .miter then greatest 1 pen.miterLimit else 1
      pen.width / 2 * if pen.cap == .square then greatest most 1.41421356 else most

/-- `DrawTreatAsHairline`, `modifyPaintForHairlines`: whether a pen that is not wider than a pixel draws lines of one pixel's
width instead, and what part of its color they have. That is so for the blend modes in which less coverage is the same as less
alpha, such as the one that puts the new color over the old one. -/
def Pen.thinness (pen : Pen) (m : Matrix) (isAntialiased : Bool) : Option Nat :=
  if pen.isFilled then none
  else if pen.width == 0 then some 256
  else if !isAntialiased then none
  else
    -- a little too long, unless the vector is horizontal or vertical
    let length (p : FPoint) : Float32 :=
      let v := m.mapVector p
      let (x, y) := (v.x.abs, v.y.abs)
      if x < y then y + x / 2 else x + y / 2
    let (a, b) := (length ⟨pen.width, 0⟩, length ⟨0, pen.width⟩)
    if a ≤ 1 && b ≤ 1 then some (truncate (middle a b * 256)).toInt.toNat else none

/-- A path as one that can become longer. -/
def Path.builder (p : Path) : PathBuilder :=
  let start := (p.verbs.reverse.findSome? fun | .move p => some p | _ => none).getD ⟨0, 0⟩
  { verbs := p.verbs.toArray, last := p.points.getLast?.getD ⟨0, 0⟩, start, convexity := p.convexity }

/-- `Draw::drawPath` in a rectangle of pixels, and the path after that. Skia asks it whether it is convex, as it is before the
matrix, only when it goes to the scan converter without being changed. -/
def Path.drawIn (p : Path) (clip : IRect) (style : Style) (isAntialiased : Bool) (m : Matrix) (setup : Setup) :
    Except Gap (Coat × Path) :=
  match style with
  | .fill =>
    let p := if m.isIdentity then p.asked else p
    ((p.transform m).fill clip isAntialiased).map ({ blits := · }, p)
  | .stroke pen dashes => do
    let thin := pen.thinness m isAntialiased
    let pen := if thin.isSome then { pen with width := 0 } else pen
    let around : IRect := ⟨clip.left - 1, clip.top - 1, clip.right + 1, clip.bottom + 1⟩
    let dashed ← match dashes with
      | some d => if p.bounds.isNone then .ok { path := p } else d.apply p pen m.growth (m.inverse.map (·.mapRect around.toFloat))
      | none => .ok { path := p, isWhole := true }
    let isHair := pen.width == 0 && !pen.isFilled && !dashed.isFilled
    let p := if pen.width == 0 && dashed.isWhole then p.asked else p
    let made ← if pen.width == 0 || dashed.isFilled then pure dashed.path else dashed.path.stroke pen m.growth setup
    let made := (made.builder.transform m).path made.rule
    let blits ←
      if !isHair then made.fill clip isAntialiased
      else if (made.bounds.getD ⟨0, 0, 0, 0⟩).isTooBig then .ok #[]
      else .ok (made.hairlines clip isAntialiased pen.cap setup.acos)
    return ({ blits, part := thin.getD 256 }, p)

/-- What is drawn in all tiles that something with these bounds touches. The drawing of a tile can change `a`. -/
def drawTiles {α : Type} (width height : Nat) (bounds : IRect) (m : Matrix) (a : α)
    (draw : α → IRect → Matrix → Except Gap (Array Coat × α)) : Except Gap (Array Coat × α) :=
  (tiles ⟨0, 0, width, height⟩ bounds).foldlM (init := (#[], a)) fun (coats, a) (tile, x, y) => do
    let (more, a) ← draw a (tile.translate (-x) (-y)) (m.thenShift (.ofInt (-x)) (.ofInt (-y)))
    return (coats ++ more.map fun c => { c with blits := c.blits.map (Blit.translate x y) }, a)

/-- The rectangle in which a shape with these bounds is drawn (`SkPaint::computeFastBounds`), in pixels. -/
def Style.area (style : Style) (m : Matrix) (bounds : FRect) : IRect :=
  (m.mapRect (bounds.outset style.reach style.reach)).roundOut

/-- `SkBitmapDevice::drawPath`: what is drawn for a path that is moved by a matrix, on a bitmap of so many pixels, and the path
after that. Nothing is for one that has a number too large. -/
def Path.draw (p : Path) (width height : Nat) (isAntialiased : Bool := true) (m : Matrix := {}) (style : Style := .fill)
    (setup : Setup := {}) : Except Gap (Array Coat × Path) :=
  match p.bounds with
  | none => .ok (#[], p)
  | some bounds => drawTiles width height (style.area m bounds) m p fun p clip m =>
      (p.drawIn clip style isAntialiased m setup).map fun (coat, p) => (#[coat], p)

/-- `SkFitsInFixed` for each side. -/
def FRect.fits (r : FRect) : Bool := [r.left, r.top, r.right, r.bottom].all fun x => x.abs ≤ 32767

/-- `Draw::drawRect` in a rectangle of pixels: a rectangle whose corners are in order. -/
def FRect.drawIn (r : FRect) (clip : IRect) (style : Style) (isAntialiased : Bool) (m : Matrix) (setup : Setup) :
    Except Gap Coat :=
  let asPath := ((({} : PathBuilder).addRect r).path.drawIn clip style isAntialiased m setup).map (·.1)
  let (p, q) := (m.map ⟨r.left, r.top⟩, m.map ⟨r.right, r.bottom⟩)
  let s := FRect.of p q
  let draw (x y : Float32) (blits : List Blit) : Except Gap Coat :=
    let around := s.outset x y
    if around.isTooBig then .ok { blits := #[] }
    else if !around.fits then asPath
    else .ok { blits := if clip.meets around.roundOut then blits.toArray else #[] }
  if !m.keepsRectangles then asPath
  else match style with
    | .fill => draw 0 0 (if isAntialiased then s.fill clip else s.fillAliased clip)
    | .stroke _ (some _) => asPath
    | .stroke pen none =>
      let fill := if isAntialiased then s.fill clip else s.fillAliased clip
      if pen.isFilled then if pen.width == 0 then draw 1 1 fill else asPath
      else if pen.width == 0 then
        let around := s.outset 1 1
        if around.isTooBig || !clip.meets around.roundOut then .ok { blits := #[] }
        else
          let blits := if isAntialiased then thinLines (some clip) (s.corners ++ [⟨s.left, s.top⟩]) else s.hairFrame clip
          .ok { blits := blits.toArray }
      else if !(r.left < r.right && r.top < r.bottom) || pen.join != .miter || pen.miterLimit < 1.41421356 then asPath
      else
        let size := m.mapVector ⟨pen.width, pen.width⟩
        let (x, y) := (size.x.abs, size.y.abs)
        draw (x / 2) (y / 2) (if isAntialiased then s.frame x y clip else s.frameAliased x y clip)

/-- `Draw::drawPoints` for one line in a rectangle of pixels. -/
def drawLineIn (p q : FPoint) (clip : IRect) (pen : Pen) (dashes : Option Dashes) (isAntialiased : Bool) (m : Matrix)
    (setup : Setup) : Except Gap (Array Coat) :=
  let asPath := ((Path.ofSteps [.move p, .line q]).drawIn clip (.stroke pen dashes) isAntialiased m setup).map (·.1)
  if pen.width == 0 && dashes.isNone && clip.toFloat.fits then
    let (p, q) := (m.map p, m.map q)
    if !(p.isFinite && q.isFinite) then .ok #[]
    else .ok #[{ blits := (if isAntialiased then thinLines (some clip) [p, q] else pixelLines (some clip) [p, q]).toArray }]
  else if !(p.isFinite && q.isFinite) then .ok #[]
  else match dashes.bind (·.boxes? p q pen clip m) with
    | some (cut, boxes) => do
      let cut ← cut.mapM fun r => ((({} : PathBuilder).addRect r).path.drawIn clip .fill isAntialiased m setup).map (·.1)
      let boxes ← boxes.mapM fun r => (FRect.of ⟨r.left, r.top⟩ ⟨r.right, r.bottom⟩).drawIn clip .fill isAntialiased m setup
      return (cut ++ boxes).toArray
    | none => asPath.map (#[·])

/-- `SkCanvas::quickReject`: whether nothing with these bounds is seen on a bitmap of so many pixels, after a matrix. That goes
for what has no width or no height at all, too. -/
def quickReject (m : Matrix) (r : FRect) (width height : Nat) : Bool :=
  -- the least of a·x + b·y at the four corners
  let low (a b : Float32) : Float32 :=
    least (least (a * r.left + b * r.top) (a * r.right + b * r.top)) (least (a * r.left + b * r.bottom) (a * r.right + b * r.bottom))
  let (left, top) := (m.tx + low m.sx m.kx, m.ty + low m.ky m.sy)
  let (right, bottom) := (m.tx + -low (-m.sx) (-m.kx), m.ty + -low (-m.ky) (-m.sy))
  let isFinite := left.isFinite && top.isFinite && right.isFinite && bottom.isFinite
  -- one pixel more on each side, which antialiasing may reach
  !isFinite || ((⟨left, top, right, bottom⟩ : FRect).inter ⟨-1, -1, .ofNat width + 1, .ofNat height + 1⟩).isNone

/-- `SkCanvas::drawPath`: what is drawn for a path, and the path after that. `bounds` are those of the shape that it stands for. -/
def Path.drawOnCanvas (p : Path) (width height : Nat) (isAntialiased : Bool := true) (m : Matrix := {})
    (bounds : Option FRect := p.bounds) (style : Style := .fill) (setup : Setup := {}) :
    Except Gap (Array Coat × Path) :=
  match bounds with
  | some r =>
    if quickReject m (r.outset style.reach style.reach) width height then .ok (#[], p)
    else p.draw width height isAntialiased m style setup
  | none => .ok (#[], p)

/-- `SkCanvas::drawRect` -/
def FRect.drawOnCanvas (r : FRect) (width height : Nat) (isAntialiased : Bool := true) (m : Matrix := {}) (style : Style := .fill)
    (setup : Setup := {}) : Except Gap (Array Coat) :=
  -- `makeSorted`
  let r : FRect := ⟨least r.left r.right, least r.top r.bottom, greatest r.left r.right, greatest r.top r.bottom⟩
  let isFinite := r.left.isFinite && r.top.isFinite && r.right.isFinite && r.bottom.isFinite
  if !isFinite || quickReject m (r.outset style.reach style.reach) width height then .ok #[]
  else (drawTiles width height (style.area m r) m () fun _ clip m =>
    (r.drawIn clip style isAntialiased m setup).map fun coat => (#[coat], ())).map (·.1)

/-- `SkCanvas::drawLine`. A line has no inside, so a pen that fills, too, only strokes it. -/
def drawLineOnCanvas (p q : FPoint) (width height : Nat) (pen : Pen) (dashes : Option Dashes) (isAntialiased : Bool := true)
    (m : Matrix := {}) (setup : Setup := {}) : Except Gap (Array Coat) :=
  let pen := { pen with isFilled := false }
  (drawTiles width height ⟨0, 0, width, height⟩ m () fun _ clip m =>
    (drawLineIn p q clip pen dashes isAntialiased m setup).map (·, ())).map (·.1)

end Raster.Skia
