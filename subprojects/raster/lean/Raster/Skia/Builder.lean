import Raster.Skia.Clip
import Raster.Skia.Edge

/-!
# From a path to its edges

Every segment that goes up or down becomes an edge (`src/core/SkEdgeBuilder.cpp`), and the edges are put in order of where they
begin (`src/core/SkTSort.h`). The sort does not keep equal edges in their order when there are more than 32, so it is Skia's
own that decides which of them comes first.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkEdgeBuilder.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkTSort.h>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkScan_AAAPath.cpp>
-/

namespace Raster.Skia

/-! ## Edges -/

/-- How edges of one kind are made: for coverage (`SkAnalyticEdge`), or for pixels that are in or out (`SkEdge`). -/
structure Maker (ε : Type) where
  /-- The edge between two points, or nothing if it has no height. -/
  ofLine : FPoint → FPoint → Option ε
  /-- The edge of a curve that turns nowhere. -/
  ofQuad : Quad → Option ε
  ofCubic : Cubic → Option ε
  /-- What a line makes of the edge before it when both are vertical and on one line: one edge in the place of both, nothing
  where they undo each other, or `none` when both stay. Lines that go opposite ways are only combined with `cull`, which says
  that a shape's right side may be missing. -/
  combine : (cull : Bool) → (last edge : ε) → Option (Option ε)

/-- `SkAnalyticEdgeBuilder::combineVertical`. -/
def combineVertical (cull : Bool) (last edge : Edge) : Option (Option Edge) :=
  let near (a b : Fixed) : Bool := abs (a - b) < 256
  let isLine := match last.kind with | .line => true | _ => false
  if edge.dx != 0 || !isLine || last.dx != 0 || edge.x != last.x then none
  else if edge.winding == last.winding then
    if edge.lowerY == last.upperY then some (some { last with upperY := edge.upperY, y := edge.upperY })
    else if near edge.upperY last.lowerY then some (some { last with lowerY := edge.lowerY })
    else none
  else if !cull then none
  else if near edge.upperY last.upperY then
    if near edge.lowerY last.lowerY then some none
    else if edge.lowerY < last.lowerY then some (some { last with upperY := edge.lowerY, y := edge.lowerY })
    else some (some { last with upperY := last.lowerY, y := last.lowerY, lowerY := edge.lowerY, winding := edge.winding })
  else if near edge.lowerY last.lowerY then
    if last.upperY < edge.upperY then some (some { last with lowerY := edge.upperY })
    else some (some { last with lowerY := last.upperY, upperY := edge.upperY, y := edge.upperY, winding := edge.winding })
  else none

/-- Edges for coverage. -/
def Edge.maker : Maker Edge := { ofLine, ofQuad, ofCubic, combine := combineVertical }

/-- `addLine`. -/
def Maker.addLine {ε : Type} (m : Maker ε) (cull : Bool) (edges : Array ε) (p q : FPoint) : Array ε :=
  match m.ofLine p q with
  | none => edges
  | some edge =>
    match edges.back?.bind (m.combine cull · edge) with
    | none => edges.push edge
    | some none => edges.pop
    | some (some last) => edges.pop.push last

/-- The edges of a segment that is not clipped. -/
def Maker.addSegment {ε : Type} (m : Maker ε) (cull : Bool) (edges : Array ε) : Segment → Array ε
  | .line p q => m.addLine cull edges p q
  | .quad q => q.monotone.foldl (fun edges q => edges ++ (m.ofQuad q).toArray) edges
  | .conic c => c.quads.foldl (init := edges) fun edges q =>
    q.monotone.foldl (fun edges q => edges ++ (m.ofQuad q).toArray) edges
  | .cubic c => c.monotone.foldl (fun edges c => edges ++ (m.ofCubic c).toArray) edges

/-- What the clip leaves of a segment. -/
def Segment.clip (clip : FRect) (cull : Bool) : Segment → List Segment
  | .line p q => clipLine clip cull p q
  | .quad q => q.clip clip cull
  | .conic c => c.quads.flatMap (Quad.clip clip cull)
  | .cubic c => c.clip clip cull

/-- Whether all points of a segment are finite. -/
def Segment.isFinite : Segment → Bool
  | .line p q => p.isFinite && q.isFinite
  | .quad q => q.p₀.isFinite && q.p₁.isFinite && q.p₂.isFinite
  | .conic c => c.p₀.isFinite && c.p₁.isFinite && c.p₂.isFinite
  | .cubic c => c.p₀.isFinite && c.p₁.isFinite && c.p₂.isFinite && c.p₃.isFinite

/-- The edge of a piece that is clipped, which turns nowhere. -/
def Maker.addPiece {ε : Type} (m : Maker ε) (cull : Bool) (edges : Array ε) : Segment → Array ε
  | .quad q => edges ++ (m.ofQuad q).toArray
  | .cubic c => edges ++ (m.ofCubic c).toArray
  | .line p q => m.addLine cull edges p q
  | .conic _ => edges

/-- `SkEdgeBuilder::buildEdges`: the edges of a path, clipped if there is a clip. A convex path keeps its right side, for it is
walked along with the left one. -/
def Path.edges {ε : Type} (m : Maker ε) (p : Path) (clip : Option FRect) : Array ε :=
  let cull := !p.isConvex
  match clip with
  | none => p.segments.foldl (m.addSegment cull) #[]
  | some clip =>
    let pieces := p.segments.flatMap (Segment.clip clip cull)
    if pieces.all Segment.isFinite then pieces.foldl (m.addPiece cull) #[] else #[]

/-! ## Their order -/

namespace Sorting

variable {α : Type} (less : α → α → Bool)

/-- Whether the element at `i` comes before the one at `j`. -/
def isBefore (a : Array α) (i j : Nat) : Bool :=
  match a[i]?, a[j]? with
  | some x, some y => less x y
  | _, _ => false

/-- Moves the element at `i` down to where it belongs, not below `left`. -/
def sink (a : Array α) (left : Nat) : (i : Nat) → Array α
  | 0 => a
  | i + 1 => if left ≤ i && isBefore less a (i + 1) i then sink (a.swapIfInBounds i (i + 1)) left i else a

/-- `SkTInsertionSort`, for the `count` elements from `left` on. -/
def insertion (a : Array α) (left count : Nat) : Array α :=
  (List.range (count - 1)).foldl (fun a i => sink less a left (left + i + 1)) a

/-- `SkTQSort_Partition`: puts the elements before the one at `pivot` to its left, and says where it is then. -/
def split (a : Array α) (left count pivot : Nat) : Array α × Nat :=
  let right := left + count - 1
  let a := a.swapIfInBounds pivot right
  let (a, place) := (List.range (count - 1)).foldl (init := (a, left)) fun (a, place) i =>
    if isBefore less a (left + i) right then (a.swapIfInBounds (left + i) place, place + 1) else (a, place)
  (a.swapIfInBounds place right, place)

/-- `SkTHeapSort_SiftDown`, with places from 1 on in the heap that begins at `left`. -/
def siftDown (left bottom : Nat) : (fuel : Nat) → (a : Array α) → (root : Nat) → Array α
  | 0, a, _ => a
  | fuel + 1, a, root =>
    let child := 2 * root
    if bottom < child then a
    else
      let child := if child < bottom && isBefore less a (left + child - 1) (left + child) then child + 1 else child
      if isBefore less a (left + root - 1) (left + child - 1) then
        siftDown left bottom fuel (a.swapIfInBounds (left + root - 1) (left + child - 1)) child
      else a

/-- The way down of `SkTHeapSort_SiftUp`: the hole goes down to a leaf. -/
def holeDown (left bottom : Nat) : (fuel : Nat) → (a : Array α) → (root : Nat) → Array α × Nat
  | 0, a, root => (a, root)
  | fuel + 1, a, root =>
    let child := 2 * root
    if bottom < child then (a, root)
    else
      let child := if child < bottom && isBefore less a (left + child - 1) (left + child) then child + 1 else child
      holeDown left bottom fuel (a.swapIfInBounds (left + root - 1) (left + child - 1)) child

/-- The way up of `SkTHeapSort_SiftUp`. -/
def holeUp (left : Nat) : (fuel : Nat) → (a : Array α) → (root : Nat) → Array α
  | 0, a, _ => a
  | fuel + 1, a, root =>
    let parent := root / 2
    if 1 ≤ parent && isBefore less a (left + parent - 1) (left + root - 1) then
      holeUp left fuel (a.swapIfInBounds (left + root - 1) (left + parent - 1)) parent
    else a

/-- `SkTHeapSort`. -/
def heap (a : Array α) (left count : Nat) : Array α :=
  let a := (List.range (count / 2)).foldl (fun a i => siftDown less left count count a (count / 2 - i)) a
  (List.range (count - 1)).foldl (init := a) fun a i =>
    let last := count - 1 - i
    let (a, root) := holeDown less left last count (a.swapIfInBounds left (left + last)) 1
    holeUp less left count a root

/-- `SkTIntroSort`: quicksort, with other sorts for few elements and for bad pivots. -/
def intro : (fuel depth : Nat) → (a : Array α) → (left count : Nat) → Array α
  | 0, _, a, _, _ => a
  | fuel + 1, depth, a, left, count =>
    if count ≤ 32 then insertion less a left count
    else if depth == 0 then heap less a left count
    else
      let (a, place) := split less a left count (left + (count - 1) / 2)
      let a := intro fuel (depth - 1) a left (place - left)
      intro fuel (depth - 1) a (place + 1) (count - (place - left) - 1)

/-- `SkTQSort`. -/
def quick (a : Array α) : Array α :=
  let n := a.size
  if n ≤ 1 then a else intro less n (2 * (if n ≤ 2 then 0 else (n - 2).log2 + 1)) a 0 n

end Sorting

/-- `compare_edges`: whether an edge comes before another one. -/
def Edge.isBefore (a b : Edge) : Bool :=
  if a.upperY != b.upperY then a.upperY < b.upperY else if a.x != b.x then a.x < b.x else a.dx < b.dx

end Raster.Skia
