import Pdf.Graphics.Bounds
import Pdf.Graphics.Content
import Pdf.Graphics.Device
import Pdf.Graphics.Region

/-!
# Marks with all that they need (ISO 32000-2, 11.6)

A soft mask and the cell of a pattern are content streams, too. Here each is read once, before anybody asks for the color of a point.
-/

namespace Pdf

open Raster (Point Transform FillRule)

/-- A look whose functions are read. One that is wrong says so to whoever asks it for a number: many are for devices with ink only. -/
structure LayerLook extends Look where
  /-- The paths of its clip. -/
  regions : List Region := clip.map fun (rule, path) => .ofClip rule path
  blackTone : Option Tone := none
  undercolorTone : Option Tone := none
  /-- One for all components, or one for each. -/
  transferTones : Option (List Tone) := none

/-- A function that a value of the graphics state is, read once: none for a name, which is `Identity` (table 57, 0xa41b90b8). -/
def Look.toneOf (place : Place) (limits : Limits) (object : Object) : Option (Except Stop Function) :=
  match place.follow object with
  | .name _ => none
  | own => some (Function.read place own limits)

/-- What it makes of a tone. -/
def Look.toneBy (read : Option (Except Stop Function)) (x : Rat) : Except FunctionFailure Rat := match read with
  | none => .ok x
  | some (.ok function) => function.single x
  | some (.error stop) => .error (.wrong stop)

/-- On a screen a place in the path of a clip leaves nothing (`Region.ofFillOn`). -/
def Look.read (look : Look) (place : Place) (limits : Limits) (isForScreen : Bool := false) : LayerLook :=
  { toLook := look, regions := look.clip.map fun (rule, path) => if isForScreen then .ofClip rule path else .ofFill rule path
    blackTone := look.blackGeneration.map fun own => toneBy (toneOf place limits own)
    undercolorTone := look.undercolorRemoval.map fun own => toneBy (toneOf place limits own)
    transferTones := look.transfer.map fun object => match place.follow object with
      | .array items => items.map fun own => toneBy (toneOf place limits own)
      | own => [toneBy (toneOf place limits own)] }

mutual

/-- A mark whose masks, patterns and functions are read, and whose curves are cut. -/
inductive Layer where
  | object (shape : Placed) (source : Source) (look : LayerLook) (mask : Option Masking)
  | group (isIsolated isKnockout : Bool) (space : Option ColorSpace) (layers : List Layer) (look : LayerLook) (mask : Option Masking)

/-- Where the color of an object comes from (11.6.2, 0xc74b5723). -/
inductive Source where
  | color (space : ColorSpace) (values : List Rat)
  /-- The cell at the origin of its pattern space, in the space of the device. It is a group that isn't isolated, whose objects meet what is below them
  (11.6.7, 0x1eb010bf), unless it stands alone (`Layer.standsAlone`). -/
  | tiling (cell : TilingPattern) (matrix : Transform) (layers : List Layer) (isAlone : Bool)
  | shading (shading : Shading) (matrix : Transform) (intent : Intent) (blackPoint : String)
  /-- From the image or the shading itself. -/
  | own

/-- A soft mask (11.6.5.1; table 142: 0xd8b9c116, 0xa94d271f, 0xef7ac079, 0x1a73d955, 0x48708c42, 0x0da0e292, 0x16dda665): a group, the
space that its colors are mixed in, and the function at the end. -/
inductive Masking where
  | mk (kind : MaskKind) (space : Option ColorSpace) (isIsolated isKnockout : Bool) (layers : List Layer) (transfer : Option Function)

end

namespace Stroke

/-- Where the middle of a line goes that is a whole number of pixels thick, so that both of its sides are sides of pixels: to the nearest such place. -/
def onGrid (pixels x : Rat) : Rat := (x - pixels / 2 + 1 / 2).floor + pixels / 2

/-- spec 070 FR14: a line on the grid has the sides of pixels at both of its own, so it has something of exactly as many pixels as it is thick, and it is not
farther than half a pixel from where it was. -/
theorem sides_are_on_the_grid (pixels : Nat) (x : Rat) :
    ∃ first : Int, onGrid pixels x - pixels / 2 = first ∧ onGrid pixels x + pixels / 2 = ((first + pixels : Int) : Rat) ∧
      onGrid pixels x - x ≤ 1 / 2 ∧ x - onGrid pixels x < 1 / 2 := by
  refine ⟨(x - (pixels : Rat) / 2 + 1 / 2).floor, ?_, ?_, ?_, ?_⟩
  · simp only [onGrid]; grind
  · simp only [onGrid, Rat.intCast_add, Rat.intCast_natCast]; grind
  · have := Rat.floor_le (x - (pixels : Rat) / 2 + 1 / 2); simp only [onGrid]; grind
  · have := Rat.lt_floor_add_one (x - (pixels : Rat) / 2 + 1 / 2); simp only [onGrid]; grind

/-- Whether a part of a path is a straight line up or down, or along a row of pixels: only these can be as thick everywhere. -/
def runs (p : Point) : Raster.Segment → Bool × Bool
  | .line q => (p ≠ q && p.x = q.x, p ≠ q && p.y = q.y)
  | _ => (false, false)

/-- A contour on the device whose straight lines along the rows and the columns of pixels lie on the grid, for the thickness of those that go up and of those
that go along. What is between them goes with its ends. -/
def contourOnGrid (up along : Rat) (contour : Raster.Contour) : Raster.Contour :=
  let stops := contour.segments.map Raster.Segment.stop
  let last := stops.getLast?.getD contour.start
  let own := ((contour.start :: stops).zip contour.segments).map fun (p, segment) => runs p segment
  -- The line that closes it, or its other end where that is the first point again.
  let (before, behind) : (Bool × Bool) × (Bool × Bool) :=
    if !contour.closed then ((false, false), (false, false))
    else if last = contour.start then (own.getLast?.getD (false, false), own.head?.getD (false, false))
    else let closing := runs last (.line contour.start); (closing, closing)
  let moves := ((contour.start :: stops).zip ((before :: own).zip (own ++ [behind]))).map fun (p, one, other) =>
    (⟨if one.1 || other.1 then onGrid up p.x - p.x else 0, if one.2 || other.2 then onGrid along p.y - p.y else 0⟩ : Point)
  let plus (p by' : Point) : Point := ⟨p.x + by'.x, p.y + by'.y⟩
  { contour with
    start := plus contour.start (moves.headD ⟨0, 0⟩)
    segments := (contour.segments.zip (moves.zip (moves.drop 1))).map fun (segment, first, last) => match segment with
      | .line p => .line (plus p last)
      | .quad c p => .quad (plus c ⟨(first.x + last.x) / 2, (first.y + last.y) / 2⟩) (plus p last)
      | .cubic c₁ c₂ p => .cubic (plus c₁ first) (plus c₂ last) (plus p last) }

end Stroke

/-- A stroke with its width and its coordinates adjusted (10.7.5: 0x8a74c705, 0xb4478d60, 0x39a52f62, 0x725cbac1): a line is as thick as the nearest whole
number of pixels, and never less than one, and one that goes along a row or a column of them has its sides where they have theirs. Nothing says how the
coordinates are adjusted (`docs/open-points.md`). -/
def Look.adjusted (look : Look) (pen : Pen) (matrix : Transform) (path : Raster.Path) : Pen × Raster.Path :=
  if !look.adjustsStrokes then (pen, path)
  else
    -- How thick a line is that goes up, and one that goes along a row: a little more where that is no fraction, so that no side is beyond its pixels.
    let size (a b : Rat) : Rat :=
      let square := a * a + b * b
      let root := Function.root square
      pen.width * if root * root = square then root else root * (1 + 1 / 2 ^ 200)
    let (up, along) := (size matrix.a matrix.c, size matrix.b matrix.d)
    let pixels (size : Rat) : Rat := max 1 (size + 1 / 2).floor
    let stretch (size : Rat) : Rat := if size = 0 then 1 else pixels size / size
    ({ pen with stretch := (stretch up, stretch along) }, path.map (Stroke.contourOnGrid (pixels up) (pixels along)))

/-- A shape with what asking it takes. -/
def Shape.placed (look : Look) (isForScreen : Bool := false) (profile : Profile := .standard) : Shape → Placed
  | .fill rule path => .fill (.ofFillOn isForScreen profile rule path)
  | .stroke pen matrix path => let (pen, path) := look.adjusted pen matrix path; .stroke (Stroked.of? pen matrix path)
  | .image own matrix => .image own matrix
  | .stencil own matrix => .stencil own matrix
  | .shading own matrix => .shading own matrix

namespace Layer


def wrong : Stop := .wrong ⟨0, .softMask⟩

/-- The space of a pattern's cells on the device (table 74): cells of the types 1 and 3 are a whole number of pixels from each other, for
which the steps and with them the cells become larger or smaller by less than a pixel (0xd6697dde, 0xe832b286, 0x917128ad), and those of
type 2 stay as they are (0x4a657816). Steps that would come to nothing stay as well, and so does a cell of type 1 that would become larger or
smaller by more than a pixel, as one can that is larger than its steps: only its steps change then (`cellSteps`). -/
def cellMatrix (cell : TilingPattern) (first : GraphicsState) : Transform :=
  let matrix := Matrix.concatenated cell.matrix first.matrix
  if cell.tilingType = 2 then matrix
  else
    let whole (x : Rat) : Rat := (x + 1 / 2).floor
    let own : Transform := { matrix with a := whole (matrix.a * cell.xStep) / cell.xStep, b := whole (matrix.b * cell.xStep) / cell.xStep
                                         c := whole (matrix.c * cell.yStep) / cell.yStep, d := whole (matrix.d * cell.yStep) / cell.yStep }
    let (w, h) := (cell.box.width, cell.box.height)
    let size (x : Rat) : Rat := if x < 0 then -x else x
    let isNear := size (own.a - matrix.a) * w + size (own.c - matrix.c) * h ≤ 1 && size (own.b - matrix.b) * w + size (own.d - matrix.d) * h ≤ 1
    if (Matrix.inverse? own).isSome && (isNear || cell.tilingType = 3) then own else matrix

/-- A pattern with the steps that its cells have on the device: a whole number of pixels for type 1, also where `cellMatrix` leaves the cell as it
is, if it stands upright or on its side. -/
def cellSteps (cell : TilingPattern) (first : GraphicsState) : TilingPattern :=
  let matrix := cellMatrix cell first
  let step (size own : Rat) : Rat := let pixels : Rat := (size * own + 1 / 2).floor; if size = 0 || pixels = 0 then own else pixels / size
  if cell.tilingType ≠ 1 then cell
  else if matrix.b = 0 && matrix.c = 0 then { cell with xStep := step matrix.a cell.xStep, yStep := step matrix.d cell.yStep }
  else if matrix.a = 0 && matrix.d = 0 then { cell with xStep := step matrix.b cell.xStep, yStep := step matrix.c cell.yStep }
  else cell

/-- How far a shape can reach on the device with its clip, in whole pixels. -/
def reach? (shape : Shape) (look : Look) : Option Rectangle := do
  let own ← match shape with
    | .fill _ path => pathExtent? path
    | .stroke pen matrix path => let (pen, path) := look.adjusted pen matrix path; pen.extent? matrix path
    | .image _ matrix | .stencil _ matrix => Rectangle.around ((Rectangle.mk 0 0 1 1).corners.map matrix.apply)
    | .shading .. => look.clip.extent?
  let r := (look.clip.extent?.map own.intersection).getD own
  return ⟨r.left.floor, r.bottom.floor, r.right.ceil, r.top.ceil⟩

/-- Whether the cell of a pattern is painted for itself, on nothing. On a screen it always is in Firefox's viewer, and in Chromium's where the cell is no wider
and no higher than what it is painted on. Every profile does so where both do (`docs/spec-issues/pdf-cell-on-what-is-below.md`). -/
def standsAlone (context : Context) (shape : Shape) (look : Look) (cell : TilingPattern) (matrix : Transform) : Bool :=
  context.isForScreen && (context.profile = .firefox || match shape, reach? shape look, Rectangle.around (cell.box.corners.map matrix.apply) with
    | .stencil .., _, _ => true
    | _, some area, some own => (own.width.ceil : Rat) ≤ area.width && (own.height.ceil : Rat) ≤ area.height
    | _, _, _ => true)

/-- The source of a shape, which says of a cell whether it stands alone. -/
def _root_.Pdf.Source.painted (context : Context) (shape : Shape) (look : Look) : Source → Source
  | .tiling cell matrix layers _ => .tiling cell matrix layers (standsAlone context shape look cell matrix)
  | source => source

/-- The marks of the cell of a pattern (8.7.3.1, 0xabe2651c; 11.6.7: 0x32423eaa, 0xfe3ed464, 0xd74c49c2, 0x4cfa0318; 8.7.3.3, 0xd05441dc):
its content with the state that its parent stream began with, clipped to its box. One without colors of its own gets the one that came with
it. -/
def cellMarks (context : Context) (depth budget : Nat) (cell : TilingPattern) (first : GraphicsState)
    (color : Option (ColorSpace × List Rat)) : Except Stop (List Mark × Nat) :=
  let matrix := cellMatrix cell first
  let state := { first.forGroup with matrix, clip := [(.nonzero, cell.box.path matrix)] }
  let state := match color with
    | some (space, values) => { state with stroking := { space, values }, nonstroking := { space, values } }
    | none => state
  Machine.runStream { context with resources := cell.resources, first := state } depth budget state color.isSome cell.content

/-- The group of a soft mask: a form with a group, in the space that was there when the mask was set (11.6.5.1, 0x7613daee). -/
def maskGroup (context : Context) (depth budget : Nat) (mask : SoftMask)
    : Except Stop ((Bool × Bool × Option ColorSpace × List Mark) × Nat) := do
  let some own := Gen.SoftMask.get context.place mask.entries Gen.SoftMask.G | throw wrong
  let .stream entries data := context.place.follow own | throw wrong
  let (machine, left) ← Machine.paintForm context depth budget { state := { context.atPage with matrix := mask.matrix, clip := [] } }
      entries data
  match machine.marks with
  | [.group isIsolated isKnockout space marks _] => return ((isIsolated, isKnockout, space, marks), left)
  | _ => throw wrong

/-- What a soft mask is beside its group: which part of that counts, and the function at the end (table 142, 0xba0bbf32 in 11.6.5.1). A
group for its light has to say its space itself (table 145, 0x0237e84a). -/
def maskKind (context : Context) (mask : SoftMask) (space : Option ColorSpace) : Except Stop (MaskKind × Option Function) := do
  let get := Gen.SoftMask.get context.place mask.entries
  let transfer ← match get Gen.SoftMask.TR with
    | none | some (.name _) => pure none
    | some own => (Function.read context.place own context.limits).map some
  if transfer.any fun function => function.domain.length ≠ 1 || function.outputs? != some 1 then throw wrong
  match get Gen.SoftMask.S, space with
  | some (.name "Alpha"), _ => return (.alpha, transfer)
  | some (.name "Luminosity"), some space =>
    let color := ((get Gen.SoftMask.BC).bind (Function.numbers? context.place)).getD space.initial
    if color.length = space.size then return (.luminosity (space.nearest color), transfer) else throw wrong
  | _, _ => throw wrong

mutual

/-- Read what some marks need, and put their layers on those before them, the last first. `depth` says how many cells of patterns and soft
masks can be in each other: each of these is a content stream, and the marks that are there already are only gone through. -/
def onto (context : Context) (depth budget : Nat) (before : List Layer) : List Mark → Except Stop (List Layer × Nat)
  | [] => .ok (before, budget)
  | .part _ isVisible marks :: rest => do
    let (before, budget) ← if isVisible then onto context depth budget before marks else pure (before, budget)
    onto context depth budget before rest
  | .object shape paint look :: rest => do
    let (source, budget) ← sourceOf context depth budget paint
    let (mask, budget) ← maskOf context depth budget look
    let placed := shape.placed look context.isForScreen context.profile
    onto context depth budget (.object placed (source.painted context shape look) (look.read context.place context.limits context.isForScreen) mask :: before) rest
  | .group isIsolated isKnockout space marks look :: rest => do
    let (layers, budget) ← onto context depth budget [] marks
    let (mask, budget) ← maskOf context depth budget look
    onto context depth budget
      (.group isIsolated isKnockout space layers.reverse (look.read context.place context.limits context.isForScreen) mask :: before) rest
termination_by marks => (depth, sizeOf marks)

/-- Where a color comes from. The cell of a pattern is a content stream of its own. -/
def sourceOf (context : Context) : (depth budget : Nat) → Paint → Except Stop (Source × Nat)
  | _, budget, .color space values => .ok (.color space values, budget)
  | _, budget, .own => .ok (.own, budget)
  | _, budget, .shading shading matrix intent blackPoint => .ok (.shading shading matrix intent blackPoint, budget)
  | 0, _, .tiling .. => .error (.limit "content streams in each other")
  | depth + 1, budget, .tiling cell first color => do
    let (marks, budget) ← cellMarks context context.limits.depth budget cell first color
    let (layers, budget) ← onto context depth budget [] marks
    return (.tiling (cellSteps cell first) (cellMatrix cell first) layers.reverse false, budget)
termination_by depth _ _ => (depth, 0)

/-- The soft mask of a look, if it has one. -/
def maskOf (context : Context) : (depth budget : Nat) → Look → Except Stop (Option Masking × Nat)
  | 0, budget, look => if look.softMask.isSome then .error (.limit "content streams in each other") else .ok (none, budget)
  | depth + 1, budget, look => do
    let some mask := look.softMask | return (none, budget)
    let ((isIsolated, isKnockout, space, marks), budget) ← maskGroup context context.limits.depth budget mask
    let (kind, transfer) ← maskKind context mask space
    let (layers, budget) ← onto context depth budget [] marks
    return (some (.mk kind space isIsolated isKnockout layers.reverse transfer), budget)
termination_by depth _ _ => (depth, 0)

end

/-- The layers of some marks, and how many operators remain in the budget of their page. -/
def ofMarks (context : Context) (depth budget : Nat) (marks : List Mark) : Except Stop (List Layer × Nat) :=
  (onto context depth budget [] marks).map fun (layers, left) => (layers.reverse, left)

end Layer

end Pdf
