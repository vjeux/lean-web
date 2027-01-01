import Pdf.Graphics.Machine
import Raster.Region

/-!
# Shapes to be asked for many points (ISO 32000-2, 8.5.3, 8.5.4 and 10.7.2)

A page asks each of its shapes for the points of many pixels. So its curves are cut into straight lines once, as fine as `tolerance` says,
and a row of pixels asks only the sides that it meets.
-/

namespace Pdf

open Raster (Point Transform FillRule Side)

/-- The straight lines that stand for a piece of a path. -/
def cut : Raster.Piece → List Raster.Edge
  | .line edge => [edge]
  | .curve c => (c.parts (halvings mostHalvings (sag c))).map (·.chord)

/-- The straight lines that stand for a path. -/
def linesOf (path : Raster.Path) : List Raster.Edge := path.pieces.flatMap cut

/-! ## The box around a path -/

/-- The points of a segment, those that only pull its curve among them. -/
def pointsOf : Raster.Segment → List Point
  | .line p => [p]
  | .quad c p => [c, p]
  | .cubic c₁ c₂ p => [c₁, c₂, p]

def pointsIn (path : Raster.Path) : List Point := path.flatMap fun contour => contour.start :: contour.segments.flatMap pointsOf

def grown (box : Raster.Box) (p : Point) : Raster.Box :=
  ⟨min box.left p.x, max box.right p.x, min box.top p.y, max box.bottom p.y⟩

/-- The least box around some points. -/
def boxAround : List Point → Raster.Box
  | [] => default
  | p :: rest => rest.foldl grown ⟨p.x, p.x, p.y, p.y⟩

theorem foldl_grown (rest : List Point) (box : Raster.Box) :
    (∀ p, box.Holds p → (rest.foldl grown box).Holds p) ∧ ∀ p ∈ rest, (rest.foldl grown box).Holds p := by
  induction rest generalizing box with
  | nil => exact ⟨fun _ h => h, by simp⟩
  | cons q rest ih =>
    obtain ⟨keeps, has⟩ := ih (grown box q)
    refine ⟨fun p h => keeps p ?_, fun p h => ?_⟩
    · simp only [Raster.Box.Holds, grown] at h ⊢; grind
    · rcases List.mem_cons.1 h with rfl | h
      · exact keeps p (by simp only [Raster.Box.Holds, grown]; grind)
      · exact has p h

theorem boxAround_holds {points : List Point} {p : Point} (h : p ∈ points) : (boxAround points).Holds p := by
  cases points with
  | nil => simp at h
  | cons q rest =>
    obtain ⟨keeps, has⟩ := foldl_grown rest ⟨q.x, q.x, q.y, q.y⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact keeps p (by simp only [Raster.Box.Holds]; grind)
    · exact has p h

open Raster (windingOf winding sidesOf winding_append sidesOf_append windingOf_detour)

/-- The lines of a contour from a point on count, outside of a box around all of its points, like one line straight back to its start. -/
theorem winding_of_pieces {box : Raster.Box} {q start : Point} (hq : box.has q = false) (hs : box.Holds start) (segments : List Raster.Segment)
    (p : Point) (hp : box.Holds p) (h : ∀ segment ∈ segments, ∀ r ∈ pointsOf segment, box.Holds r) :
    winding (sidesOf ((Raster.piecesFrom start p segments).flatMap cut)) q.x q.y = windingOf p start q.x q.y := by
  induction segments generalizing p with
  | nil => rfl
  | cons segment rest ih =>
    have later := fun r hr => ih r hr fun one isThere => h one (List.mem_cons_of_mem _ isThere)
    have own := h segment List.mem_cons_self
    cases segment with
    | line r =>
      have hr := own r (by simp [pointsOf])
      simp only [Raster.piecesFrom, List.flatMap_cons, sidesOf_append, winding_append, later r hr]
      exact windingOf_detour hp hr hs hq
    | quad c r =>
      have hc := own c (by simp [pointsOf])
      have hr := own r (by simp [pointsOf])
      have inside : (Raster.Cubic.ofQuad p c r).In box := by
        simp only [Raster.Cubic.In, Raster.Cubic.ofQuad, Raster.Box.Holds] at hp hc hr ⊢
        refine ⟨hp, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, hr⟩ <;> grind
      simp only [Raster.piecesFrom, List.flatMap_cons, sidesOf_append, winding_append, later r hr, cut, inside.winding hq]
      exact windingOf_detour hp hr hs hq
    | cubic c₁ c₂ r =>
      have hr := own r (by simp [pointsOf])
      have inside : (Raster.Cubic.mk p c₁ c₂ r).In box := ⟨hp, own c₁ (by simp [pointsOf]), own c₂ (by simp [pointsOf]), hr⟩
      simp only [Raster.piecesFrom, List.flatMap_cons, sidesOf_append, winding_append, later r hr, cut, inside.winding hq]
      exact windingOf_detour hp hr hs hq

/-- spec 070 FR14: outside of the box around its points a path has nothing, for each contour of it comes back to where it began. -/
theorem winding_outside (path : Raster.Path) {q : Point} (hq : (boxAround (pointsIn path)).has q = false) :
    winding (sidesOf (linesOf path)) q.x q.y = 0 := by
  suffices all : ∀ part : Raster.Path, (∀ p ∈ pointsIn part, (boxAround (pointsIn path)).Holds p) →
      winding (sidesOf (linesOf part)) q.x q.y = 0 from all path fun _ h => boxAround_holds h
  intro part holds
  induction part with
  | nil => rfl
  | cons contour rest ih =>
    simp only [pointsIn, List.flatMap_cons, List.mem_append, List.mem_cons, List.mem_flatMap] at holds ih
    have start := holds contour.start (.inl (.inl rfl))
    have own := winding_of_pieces hq start contour.segments contour.start start fun one isThere r hr =>
      holds r (.inl (.inr ⟨one, isThere, hr⟩))
    have rest := ih fun p h => holds p (.inr h)
    simp only [linesOf, Raster.Path.pieces, List.flatMap_cons, List.flatMap_append, sidesOf_append, winding_append] at rest ⊢
    rw [own, rest, Raster.windingOf_eq]
    simp

/-- What a path fills, by its sides. -/
structure Region where
  rule : FillRule
  sides : List Side
  /-- Subpaths of nothing but one place. Each has its pixel (8.5.3.3.1, 0x7352efc7), also in a clip (8.5.4, 0x06e01969). -/
  places : List Point := []
  /-- Outside of it there is nothing but the places. -/
  box : Raster.Box

namespace Region

def ofClip (rule : FillRule) (path : Raster.Path) : Region :=
  { rule, sides := Raster.sidesOf (linesOf path), box := boxAround (pointsIn path) }

/-- What a path has where it is filled, or as a clip by the text. -/
def ofFill (rule : FillRule) (path : Raster.Path) : Region :=
  let isPlace (contour : Raster.Contour) : Bool := contour.segments.all fun segment => segment.stop == contour.start
  { ofClip rule path with places := (path.filter isPlace).map (·.start) }

/-- What a path has on a screen, where a subpath of one place has nothing in Firefox's viewer, and in no viewer if it is only closed or a clip
(`docs/spec-issues/pdf-subpath-of-one-place.md`). -/
def ofFillOn (isForScreen : Bool) (profile : Profile) (rule : FillRule) (path : Raster.Path) : Region :=
  if !isForScreen then ofFill rule path
  else if profile = .firefox then ofClip rule path
  else ofFill rule (path.filter fun contour => !contour.segments.isEmpty)

/-- Whether a point is in it. -/
def has (region : Region) (p : Point) : Bool :=
  region.box.has p && region.rule.fills (Raster.winding region.sides p.x p.y)
    || region.places.any fun q => q.x.floor == p.x.floor && q.y.floor == p.y.floor

/-- spec 070 FR14: what a path fills or clips is decided by the winding number alone: its box takes nothing away. -/
theorem has_by_winding (rule : FillRule) (path : Raster.Path) (p : Point) :
    ((ofClip rule path).box.has p && rule.fills (Raster.winding (ofClip rule path).sides p.x p.y))
      = rule.fills (Raster.winding (Raster.sidesOf (linesOf path)) p.x p.y) := by
  cases h : (ofClip rule path).box.has p with
  | true => rfl
  | false => rw [winding_outside path h, rule.fills_zero]; rfl

/-- Whether a rectangle, but for its edges, has nothing of the box. -/
def misses (region : Region) (r : Rectangle) : Bool :=
  region.box.right ≤ r.left || r.right ≤ region.box.left || region.box.bottom ≤ r.bottom || r.top ≤ region.box.top

/-- The same for a band across the whole page. -/
def missesBand (region : Region) (above below : Rat) : Bool := region.box.bottom ≤ above || below ≤ region.box.top

/-- A polygon by its corners. -/
def ofPolygon : List Point → Region
  | [] => ofClip .nonzero []
  | first :: rest => ofClip .nonzero [{ start := first, segments := rest.map .line }]

/-- A region that is a path with its box. -/
def IsOfPath (region : Region) : Prop :=
  ∃ path : Raster.Path, region.sides = Raster.sidesOf (linesOf path) ∧ region.box = boxAround (pointsIn path)

theorem ofClip_isOfPath (rule : FillRule) (path : Raster.Path) : (ofClip rule path).IsOfPath := ⟨path, rfl, rfl⟩
theorem ofFill_isOfPath (rule : FillRule) (path : Raster.Path) : (ofFill rule path).IsOfPath := ⟨path, rfl, rfl⟩
theorem ofPolygon_isOfPath (corners : List Point) : (ofPolygon corners).IsOfPath := by cases corners <;> exact ⟨_, rfl, rfl⟩

/-- What of it a band across the page can meet. -/
def within (region : Region) (above below : Rat) : Region := { region with sides := Raster.sidesWithin region.sides above below }

/-- spec 070 FR14: for the points between two heights only the sides count that have a part there. -/
theorem has_within (region : Region) (above below : Rat) (p : Point) (h : above ≤ p.y) (h' : p.y < below) :
    (region.within above below).has p = region.has p := by
  have same : ∀ sides : List Side, Raster.winding (Raster.sidesWithin sides above below) p.x p.y = Raster.winding sides p.x p.y := by
    intro sides
    induction sides with
    | nil => rfl
    | cons side rest ih =>
      unfold Raster.sidesWithin at ih ⊢
      rw [List.filter_cons]
      split
      · simp only [Raster.winding, ih]
      · rename_i isOut
        have : side.meets p.y = false := by
          simp only [Side.meets, Bool.and_eq_false_iff, decide_eq_false_iff_not, Rat.not_le, Rat.not_lt]
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Rat.not_lt] at isOut
          by_cases isBelow : side.top < below
          · exact .inr (Rat.le_trans (isOut isBelow) h)
          · exact .inl (by have := Rat.not_lt.mp isBelow; grind)
        simp only [Raster.winding, ih, this, Bool.false_and, Bool.false_eq_true, ite_false, Int.zero_add]
  simp only [has, within, same]

end Region

/-- A stroke by its lines, in the space that its pen is in. -/
structure Stroked where
  pen : Pen
  /-- To that space from the device. -/
  back : Transform
  traces : List Stroke.Trace
  /-- The pieces that it is made of, for whoever asks for whole pixels: polygons on the device, and parts of disks in the space of the pen
  (`Stroke.Piece`). -/
  pieces : Thunk (List Region × List (Point × List Point))

namespace Stroked

/-- The stroke of a path (`Pen.strokes`), or nothing for a transformation that has no way back. -/
def of? (pen : Pen) (matrix : Transform) (path : Raster.Path) : Option Stroked :=
  (pen.traced? matrix path).map fun (pen, space, back, traces) =>
    { pen, back, traces
      pieces := Thunk.mk fun _ =>
        let all := traces.flatMap (·.pieces pen)
        (all.filterMap fun | .polygon corners => some (.ofPolygon (corners.map space.apply)) | .disk .. => none,
          all.filterMap fun | .polygon _ => none | .disk center ahead => some (center, ahead)) }

def has (stroked : Stroked) (p : Point) : Bool := let q := stroked.back.apply p; stroked.traces.any (·.has stroked.pen q)

end Stroked

/-- Where a layer is: a shape that is ready to be asked. -/
inductive Placed where
  | fill (region : Region)
  /-- Nothing for a pen that cannot paint. -/
  | stroke (stroked : Option Stroked)
  | image (image : Image) (matrix : Transform)
  | stencil (stencil : Stencil) (matrix : Transform)
  | shading (shading : Shading) (matrix : Transform)

end Pdf
