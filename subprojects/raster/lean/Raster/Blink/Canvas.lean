import Raster.Blink.CanvasPath
import Raster.Skia.Device

/-!
# A canvas that is drawn on, in Chromium

The calls of a canvas's context that move, fill and stroke (`Canvas2DRecorderContext` in
`third_party/blink/renderer/modules/canvas/canvas2d/canvas_2d_recorder_context.cc`), with the state that they use. Everything is
drawn in opaque black here, over what is there.

A canvas does not draw at once: it records what to draw, and draws all of it when its pixels are asked for (`flush`). What was
recorded before has an effect on some decisions: a path is asked whether it is convex only while less than six slow ones are
recorded, and after some paths a line is drawn as a path, too. Chromium draws also when a recording takes more than 2 MB, which is
some ten thousand calls; that is not here.

Converted from Chromium 159.0.8154.112, from these files:

* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/modules/canvas/canvas2d/canvas_2d_recorder_context.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/modules/canvas/canvas2d/canvas_2d_recorder_context.h>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/modules/canvas/canvas2d/canvas_rendering_context_2d_state.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/modules/canvas/canvas2d/canvas_rendering_context_2d_state.h>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/core/html/canvas/canvas_rendering_context.h>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/cc/paint/record_paint_canvas.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/cc/paint/record_paint_canvas.h>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/cc/paint/paint_op_buffer.h>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/cc/paint/paint_op.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/cc/paint/path_effect.cc>
-/

namespace Raster.Blink

open Skia

/-- What `save` keeps and `restore` brings back, but for the clip, colors and text. -/
structure State where
  matrix : Transform := {}
  /-- `lineWidth`, `lineCap`, `lineJoin` and `miterLimit`. -/
  pen : Pen := { miterLimit := 10 }
  /-- `setLineDash`: the numbers of the list, twice if there is an odd number of them. -/
  dashes : List Float32 := []
  dashOffset : Float32 := 0
deriving Inhabited, Repr

/-- What Chromium knows of the calls that it recorded. -/
structure Recording where
  /-- Whether one of them draws, even if nothing can be seen of it. -/
  draws : Bool := false
  /-- The matrix, as Skia gets it by the calls that change it. -/
  matrix : Matrix := {}
  /-- How many slow paths there are, up to six (`num_slow_paths_up_to_min_for_MSAA` of `cc::PaintOpBuffer`). -/
  slow : Nat := 0
  /-- How many paths there were since the last five lines, and lines since the last five paths. More than four paths make a line a
  path, too (`RecordPaintCanvas::drawLine`). -/
  paths : Nat := 0
  lines : Nat := 0
deriving Inhabited

/-- A canvas of so many pixels. -/
structure Canvas where
  width : Nat
  height : Nat
  path : CanvasPath := {}
  state : State := {}
  /-- The states that `save` kept, each with the matrix that Skia had then. -/
  saved : List (State × Matrix) := []
  recording : Recording := {}
  /-- What was drawn, one over the other. -/
  coats : Array Coat := #[]
  setup : Setup := {}
deriving Inhabited

namespace Canvas

/-! ## The matrix -/

/-- `SetTransform`, and what a change of the matrix does to the path: it is moved by the change undone. A matrix without inverse
leaves the path as it is, and points that come then are moved by it at once. -/
def setMatrix (c : Canvas) (t : Transform) (skia : Matrix) (undo : Transform) : Canvas :=
  let path := { c.path with flat := if t.isInvertible then none else some t }
  { c with
    state := { c.state with matrix := t }, recording := { c.recording with matrix := skia }
    path := if t.isInvertible then path.transform undo else path }

/-- `scale` -/
def scale (c : Canvas) (x y : Float) : Canvas :=
  let (x', y') := (clamped x, clamped y)
  let t := c.state.matrix.afterScale (widen x') (widen y')
  if !(x.isFinite && y.isFinite) || c.state.matrix.isSame t then c
  else
    c.setMatrix t (c.recording.matrix.afterScale x' y') (Transform.afterScale {} (1 / widen x') (1 / widen y'))

/-- `rotate`. The angle goes to Skia in degrees. -/
def rotate (c : Canvas) (angle : Float) : Canvas :=
  let t := c.state.matrix.afterTurn angle
  if !angle.isFinite || c.state.matrix.isSame t then c
  else
    let to := onCircle (radians (clamped (angle * (180 / 3.141592653589793))))
    c.setMatrix t (c.recording.matrix.join (.turn to.y to.x)) (Transform.afterTurn {} (-angle))
where
  onCircle (angle : Float32) : FPoint := PathBuilder.onCircle angle
  radians (degrees : Float32) : Float32 := PathBuilder.radians degrees

/-- `translate`. It does nothing while the matrix has no inverse. -/
def translate (c : Canvas) (x y : Float) : Canvas :=
  let (x', y') := (clamped x, clamped y)
  let t := c.state.matrix.afterShift (widen x') (widen y')
  if !c.state.matrix.isInvertible || !(x.isFinite && y.isFinite) || c.state.matrix.isSame t then c
  else c.setMatrix t (c.recording.matrix.afterShift x' y') (.shift (-widen x') (-widen y'))

/-- `transform` -/
def transform (c : Canvas) (a b c' d e f : Float) : Canvas :=
  match Transform.ofScript a b c' d e f with
  | none => c
  | some u =>
    let t := c.state.matrix.mul u
    if c.state.matrix.isSame t then c else c.setMatrix t (c.recording.matrix.join u.toSkia) u.inverse

/-- `resetTransform`. The path is where it was when the matrix lost its inverse. -/
def resetTransform (c : Canvas) : Canvas :=
  let t := c.state.matrix
  if t.isIdentity then c
  else
    let path := { c.path with flat := none }
    { c with
      state := { c.state with matrix := {} }, recording := { c.recording with matrix := {} }
      path := if t.isInvertible then path.transform t else path }

/-- `setTransform` -/
def setTransform (c : Canvas) (a b c' d e f : Float) : Canvas :=
  if [a, b, c', d, e, f].all Float.isFinite then c.resetTransform.transform a b c' d e f else c

/-! ## The state -/

def save (c : Canvas) : Canvas := { c with saved := (c.state, c.recording.matrix) :: c.saved }

/-- `restore`. The path stays where it is on the canvas. -/
def restore (c : Canvas) : Canvas :=
  match c.saved with
  | [] => c
  | (state, matrix) :: saved =>
    let move (path : CanvasPath) (t u : Transform) : CanvasPath := if t.isInvertible && !t.isIdentity then path.transform u else path
    let path := move c.path c.state.matrix c.state.matrix
    let path := { path with flat := if state.matrix.isInvertible then none else some state.matrix }
    { c with state, saved, recording := { c.recording with matrix }, path := move path state.matrix state.matrix.inverse }

/-- Changes the pen. -/
def setPen (c : Canvas) (f : Pen → Pen) : Canvas := { c with state := { c.state with pen := f c.state.pen } }

/-- `lineWidth`: a number that is not finite or not above 0 changes nothing. -/
def setLineWidth (c : Canvas) (x : Float) : Canvas :=
  if x.isFinite && 0 < x then c.setPen ({ · with width := clamped x }) else c

/-- `miterLimit` -/
def setMiterLimit (c : Canvas) (x : Float) : Canvas :=
  if x.isFinite && 0 < x then c.setPen ({ · with miterLimit := clamped x }) else c

/-- `lineCap`: any other word changes nothing. -/
def setLineCap (c : Canvas) (name : String) : Canvas :=
  match name with
  | "butt" => c.setPen ({ · with cap := .butt })
  | "round" => c.setPen ({ · with cap := .round })
  | "square" => c.setPen ({ · with cap := .square })
  | _ => c

/-- `lineJoin` -/
def setLineJoin (c : Canvas) (name : String) : Canvas :=
  match name with
  | "miter" => c.setPen ({ · with join := .miter })
  | "round" => c.setPen ({ · with join := .round })
  | "bevel" => c.setPen ({ · with join := .bevel })
  | _ => c

/-- `setLineDash`: a list with a number that is not finite or below 0 changes nothing. -/
def setLineDash (c : Canvas) (lengths : List Float) : Canvas :=
  if lengths.all fun x => x.isFinite && 0 ≤ x then
    let dashes := (if lengths.length % 2 == 0 then lengths else lengths ++ lengths).map clamped
    { c with state := { c.state with dashes } }
  else c

/-- `lineDashOffset` -/
def setLineDashOffset (c : Canvas) (x : Float) : Canvas :=
  if x.isFinite then { c with state := { c.state with dashOffset := clamped x } } else c

/-! ## Drawing -/

/-- `UpdateLineDash`: whether the pen has dashes for Chromium, and those that Skia makes of them. It makes none when all of them
together are longer than any number is, but the recording still counts them. -/
def dashing (c : Canvas) : Bool × Option Dashes :=
  if c.state.dashes.all (· == 0) then (false, none) else (true, Dashes.of c.state.dashes c.state.dashOffset)

/-- `InflateStrokeRect`: how far from a shape Chromium thinks that its stroke can be. -/
def reach (s : State) : Float32 :=
  let half := widen s.pen.width / 2
  clamped (if s.pen.join == .miter then half * widen s.pen.miterLimit
    else if s.pen.cap == .square then half * widen (1.41421354 : Float32) else half)

/-- `ReleaseMainRecording`, `RestoreMatrixClipStack`: a new recording, if something was drawn. Skia gets the matrix of each state as
it is then, and not by the calls that led to it. -/
def flush (c : Canvas) : Canvas :=
  if !c.recording.draws then c
  else
    { c with
      recording := { c.recording with draws := false, slow := 0, matrix := c.state.matrix.toSkia }
      saved := c.saved.map fun (state, _) => (state, state.matrix.toSkia) }

/-- Something new in the recording, with how many slow paths it counts for. -/
def record (c : Canvas) (coats : Array Coat) (slow : Nat := 0) : Canvas :=
  let slow := if c.recording.slow < 6 then c.recording.slow + slow else c.recording.slow
  { c with coats := c.coats ++ coats, recording := { c.recording with draws := true, slow } }

/-- `RecordPaintCanvas::drawPath`: what is recorded for a path, and the path after that, of which Skia may know more now.

Chromium counts slow paths up to six (`AnalyzeAddedOp`, `DrawPathOp::CountSlowPaths`): those that are not convex, but for small
ones that are filled and may be drawn again, and for strokes without a width; and one more for dashes. For that it asks the path
whether it is convex, as it is before the matrix, and Skia remembers the answer. Once there are six, a path is only asked when it is
drawn, and rounding can have changed the answer. -/
def drawPath (c : Canvas) (p : Skia.Path) (isVolatile isStroked : Bool) : Except Gap (Canvas × Skia.Path) := do
  let (paths, lines) := (c.recording.paths + 1, c.recording.lines)
  let c := { c with recording := { c.recording with paths, lines := if 4 < paths then 0 else lines } }
  let (isDashed, dashes) := c.dashing
  let p := if c.recording.slow < 6 then p.asked else p
  let isSmall := match p.bounds with
    | some r => r.right - r.left < 64 && r.bottom - r.top < 64
    | none => true
  let isSlow := !p.isConvex && if isStroked then c.state.pen.width != 0 else isVolatile || !isSmall
  let slow := (if isStroked && isDashed then 1 else 0) + if isSlow then 1 else 0
  let style : Style := if isStroked then .stroke c.state.pen dashes else .fill
  let (coats, p) ← p.drawOnCanvas c.width c.height true c.recording.matrix (style := style) (setup := c.setup)
  return (c.record coats slow, p)

/-- `RecordPaintCanvas::drawLine` -/
def drawLine (c : Canvas) (p q : FPoint) : Except Gap Canvas := do
  let (lines, paths) := (c.recording.lines + 1, c.recording.paths)
  let paths := if 4 < lines then 0 else paths
  let c := { c with recording := { c.recording with lines, paths } }
  let (isDashed, dashes) := c.dashing
  -- a line with one dash and one gap is not slow
  let slow := if !isDashed || (c.state.pen.cap != .round && c.state.dashes.length == 2) then 0 else 1
  let coats ← if 4 < paths then
      (Skia.Path.ofSteps [.move p, .line q]).drawOnCanvas c.width c.height true c.recording.matrix
        (style := .stroke c.state.pen dashes) (setup := c.setup) |>.map (·.1)
    else drawLineOnCanvas p q c.width c.height c.state.pen dashes true c.recording.matrix c.setup
  return c.record coats slow

/-- `DrawArcImpl`: a closed arc is a path of its own, or an ellipse if it is all of one. -/
def drawArc (c : Canvas) (a : Arc) (isStroked : Bool) : Except Gap Canvas := do
  let (isDashed, dashes) := c.dashing
  let style : Style := if isStroked then .stroke c.state.pen dashes else .fill
  let oval := around a.center a.radius a.radius
  let finite (x : Float32) : Float32 := if x.isFinite then x else 0
  let (first, sweep) := (finite (degrees a.start), finite (degrees a.sweep))
  let draw (p : Skia.Path) (bounds : Option FRect) : Except Gap (Array Coat) :=
    (p.drawOnCanvas c.width c.height true c.recording.matrix bounds style c.setup).map (·.1)
  let coats ←
    if !a.closed then
      match Skia.Path.ofArc oval first sweep !isStroked with
      | some p => draw p (some oval)
      | none => .ok #[]
    else if isNearZero (sweep.abs - 360) then draw (({} : PathBuilder).addOval oval).path (some oval)
    else
      let p := (({} : PathBuilder).arcTo oval first sweep false).close.path
      draw p p.bounds
  return c.record coats (if isStroked && isDashed then 1 else 0)

/-- `RecordPaintCanvas::drawRect` -/
def drawRect (c : Canvas) (r : Rect) (isStroked : Bool) (clears : Bool := false) : Except Gap Canvas := do
  let (isDashed, dashes) := c.dashing
  let style : Style := if isStroked then .stroke c.state.pen dashes else .fill
  let coats ← r.toSkia.drawOnCanvas c.width c.height (!clears) c.recording.matrix style c.setup
  return c.record (coats.map ({ · with clears })) (if isStroked && isDashed then 1 else 0)

/-- `DrawPathInternal`: what `fill` and `stroke` draw. Nothing is there for a path that does not reach the canvas, and for the stroke
of one whose points are all the same. A line is never filled, and the rule means nothing for an arc. -/
def draw (c : Canvas) (rule : FillRule) (isStroked : Bool) : Except Gap Canvas :=
  let bounds := c.path.bounds
  let isPoint := bounds.width == 0 && bounds.height == 0
  let bounds := if isStroked then bounds.outset (reach c.state) else bounds
  if c.path.isEmpty || (isStroked && isPoint) || !c.state.matrix.isInvertible || !c.state.matrix.reaches bounds c.width c.height then
    .ok c
  else match c.path.simple with
    | .line p q => if isStroked then c.drawLine p q else .ok c
    | .arc a => c.drawArc a isStroked
    | _ => do
      let path := c.path.withSteps
      let p : Skia.Path := { path.builder.path rule with convexity := path.convexity.or path.builder.convexity }
      let (c, p) ← c.drawPath p path.isVolatile isStroked
      return { c with path := { path with convexity := p.convexity } }

def fill (c : Canvas) (rule : FillRule := .nonzero) : Except Gap Canvas := c.draw rule false

def stroke (c : Canvas) : Except Gap Canvas := c.draw .nonzero true

/-- `ValidateRectForCanvas`, `AdjustRectForCanvas`: the rectangle that a script means, with sides that are not below 0. There is none
if a number is not finite or both sides are 0. -/
def rectangle? (x y width height : Float) : Option Rect :=
  if !([x, y, width, height].all Float.isFinite) || (width == 0 && height == 0) then none
  else
    let (x, width) := if width < 0 then (x + width, -width) else (x, width)
    let (y, height) := if height < 0 then (y + height, -height) else (y, height)
    some (.of (clamped x) (clamped y) (clamped width) (clamped height))

def fillRect (c : Canvas) (x y width height : Float) : Except Gap Canvas :=
  match rectangle? x y width height with
  | none => .ok c
  | some r =>
    if c.state.matrix.isInvertible && c.state.matrix.reaches r c.width c.height then c.drawRect r false else .ok c

/-- `strokeRect`: a rectangle without a width or a height is a line that goes back. -/
def strokeRect (c : Canvas) (x y width height : Float) : Except Gap Canvas :=
  match rectangle? x y width height with
  | none => .ok c
  | some r =>
    let bounds := r.outset (reach c.state)
    let isNothing := !(bounds.x.isFinite && bounds.y.isFinite && bounds.width.isFinite && bounds.height.isFinite) ||
      (bounds.width == 0 && bounds.height == 0)
    if isNothing || !c.state.matrix.isInvertible || !c.state.matrix.reaches bounds c.width c.height then .ok c
    else if decide (0 < r.width) != decide (0 < r.height) then
      (c.drawPath (.ofSteps [.move ⟨r.x, r.y⟩, .line ⟨r.right, r.bottom⟩, .close]) false true).map (·.1)
    else c.drawRect r true

/-- `clearRect`. When it covers all of the canvas, what was recorded before is dropped. -/
def clearRect (c : Canvas) (x y width height : Float) : Except Gap Canvas :=
  match rectangle? x y width height with
  | none => .ok c
  | some r =>
    if !c.state.matrix.isInvertible then .ok c
    else if c.state.matrix.covers r c.width c.height then { c.flush with coats := #[] }.drawRect r false true
    else if c.state.matrix.reaches r c.width c.height then c.drawRect r false true
    else .ok c

/-- The alpha of each pixel, row by row. -/
def alphas (c : Canvas) : ByteArray := Skia.alphas c.width c.height c.coats

end Canvas

end Raster.Blink
