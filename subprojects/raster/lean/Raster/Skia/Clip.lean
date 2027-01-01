import Raster.Skia.Cubics
import Raster.Skia.Path

/-!
# Clipping a path

A path that leaves the area to draw is cut at its edges first (`src/core/SkLineClipper.cpp`, `src/core/SkEdgeClipper.cpp`).
What is above and below is left out. What is to the left becomes vertical lines along the left edge, for it still counts for
what is inside to the right of it; so does what is to the right, unless nothing needs it there.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkLineClipper.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkEdgeClipper.cpp>
-/

namespace Raster.Skia

/-- A number moved between two others, whichever of them is the lower one (`pin_unsorted`). -/
def pinBetween (x a b : Float32) : Float32 :=
  let (a, b) := if b < a then (b, a) else (a, b)
  if x < a then a else if b < x then b else x

/-- `sk_float_midpoint`. -/
def midpoint (a b : Float32) : Float32 := narrow (0.5 * (widen a + widen b))

/-- `sect_with_vertical`: the height of a line at x. -/
def heightAt (p q : FPoint) (x : Float32) : Float32 :=
  if (q.x - p.x).abs ≤ 1 / 4096 then midpoint p.y q.y
  else
    let (x₀, y₀, x₁, y₁) := (widen p.x, widen p.y, widen q.x, widen q.y)
    narrow (y₀ + (widen x - x₀) * (y₁ - y₀) / (x₁ - x₀))

/-- `sect_with_horizontal`: where a line is at the height y. -/
def placeAt (p q : FPoint) (y : Float32) : Float32 :=
  pinBetween (heightAt p.flip q.flip y) p.x q.x

/-- `SkLineClipper::ClipLine`. With `cull`, what is to the right of the clip is left out. -/
def clipLine (clip : FRect) (cull : Bool) (p q : FPoint) : List Segment :=
  let (upper, lower) := if p.y < q.y then (p, q) else (q, p)
  if lower.y ≤ clip.top || clip.bottom ≤ upper.y then []
  else
    let cut (r : FPoint) : FPoint :=
      if r.y < clip.top then ⟨placeAt p q clip.top, clip.top⟩
      else if clip.bottom < r.y then ⟨placeAt p q clip.bottom, clip.bottom⟩
      else r
    let (a, b) := (cut p, cut q)
    let (first, last, reverse) := if p.x < q.x then (a, b, false) else (b, a, true)
    if last.x ≤ clip.left then [.line ⟨clip.left, a.y⟩ ⟨clip.left, b.y⟩]
    else if clip.right ≤ first.x then if cull then [] else [.line ⟨clip.right, a.y⟩ ⟨clip.right, b.y⟩]
    else
      let side (x : Float32) : FPoint := ⟨x, pinBetween (heightAt a b x) a.y b.y⟩
      let left := if first.x < clip.left then [⟨clip.left, first.y⟩, side clip.left] else [first]
      let right := if clip.right < last.x then [side clip.right, ⟨clip.right, last.y⟩] else [last]
      let points := if reverse then (left ++ right).reverse else left ++ right
      points.zipWith .line points.tail

/-- `quick_reject` and the bounds before it: whether some points are all above the clip or all below. -/
def isAboveOrBelow (clip : FRect) (points : List FPoint) : Bool :=
  points.all (·.y ≤ clip.top) || points.all (clip.bottom ≤ ·.y)

/-- A vertical line, from below to above when `reverse` says so. -/
def wall (x y₀ y₁ : Float32) (reverse : Bool) : Segment :=
  if reverse then .line ⟨x, y₁⟩ ⟨x, y₀⟩ else .line ⟨x, y₀⟩ ⟨x, y₁⟩

namespace Quad

/-- The curve from its end to its start. -/
def reverse (q : Quad) : Quad := ⟨q.p₂, q.p₁, q.p₀⟩

/-- `chopMonoQuadAtY`: the parts of the curve before and after it has the height y. -/
def chopAt (q : Quad) (y : Float32) : Option (Quad × Quad) :=
  let (a, b, c) := (q.p₀.y, q.p₁.y, q.p₂.y)
  (unitRoots (a - b - b + c) (2 * (b - a)) (a - y)).head?.map q.chop

/-- The curve below y, when it starts above. -/
def below (q : Quad) (y : Float32) : Quad :=
  if q.p₀.y < y then
    let clamp (p : FPoint) : FPoint := if p.y < y then ⟨p.x, y⟩ else p
    match q.chopAt y with
    | some (_, r) => ⟨⟨r.p₀.x, y⟩, clamp r.p₁, q.p₂⟩
    | none => ⟨clamp q.p₀, clamp q.p₁, clamp q.p₂⟩
  else q

/-- The curve above y, when it ends below. -/
def above (q : Quad) (y : Float32) : Quad :=
  if y < q.p₂.y then
    let clamp (p : FPoint) : FPoint := if y < p.y then ⟨p.x, y⟩ else p
    match q.chopAt y with
    | some (r, _) => ⟨q.p₀, clamp r.p₁, ⟨r.p₂.x, y⟩⟩
    | none => ⟨clamp q.p₀, clamp q.p₁, clamp q.p₂⟩
  else q

/-- `clipMonoQuad`: what the clip leaves of a curve that turns nowhere, neither in x nor in y. -/
def clipMonotone (clip : FRect) (cull : Bool) (q : Quad) : List Segment :=
  let (q, reverse) := if q.p₂.y < q.p₀.y then (q.reverse, true) else (q, false)
  if q.p₂.y ≤ clip.top || clip.bottom ≤ q.p₀.y then []
  else
    let q := (q.below clip.top).above clip.bottom
    let (q, reverse) := if q.p₂.x < q.p₀.x then (q.reverse, !reverse) else (q, reverse)
    let curve (q : Quad) : Segment := .quad (if reverse then q.reverse else q)
    if q.p₂.x ≤ clip.left then [wall clip.left q.p₀.y q.p₂.y reverse]
    else if clip.right ≤ q.p₀.x then if cull then [] else [wall clip.right q.p₀.y q.p₂.y reverse]
    else
      let toTheRight (q : Quad) : List Segment :=
        if clip.right < q.p₂.x then
          let clamp (p : FPoint) : FPoint := if clip.right < p.x then ⟨clip.right, p.y⟩ else p
          match q.flip.chopAt clip.right with
          | some (r, s) =>
            let (r, s) := (r.flip, s.flip)
            [curve ⟨r.p₀, clamp r.p₁, ⟨clip.right, r.p₂.y⟩⟩, wall clip.right r.p₂.y s.p₂.y reverse]
          | none => [curve ⟨q.p₀, clamp q.p₁, clamp q.p₂⟩]
        else [curve q]
      if q.p₀.x < clip.left then
        match q.flip.chopAt clip.left with
        | some (r, s) =>
          let (r, s) := (r.flip, s.flip)
          let p₁ : FPoint := if s.p₁.x < clip.left then ⟨clip.left, s.p₁.y⟩ else s.p₁
          wall clip.left r.p₀.y r.p₂.y reverse :: toTheRight ⟨⟨clip.left, s.p₀.y⟩, p₁, q.p₂⟩
        | none => [wall clip.left q.p₀.y q.p₂.y reverse]
      else toTheRight q

/-- `SkEdgeClipper::clipQuad`. -/
def clip (clip : FRect) (cull : Bool) (q : Quad) : List Segment :=
  if isAboveOrBelow clip [q.p₀, q.p₁, q.p₂] then []
  else (q.monotone.flatMap fun q => q.flip.monotone.map flip).flatMap (clipMonotone clip cull)

end Quad

namespace Cubic

/-- The curve from its end to its start. -/
def reverse (c : Cubic) : Cubic := ⟨c.p₃, c.p₂, c.p₁, c.p₀⟩

/-- The curve below y, when it starts above (the first half of `chop_cubic_in_Y`). -/
def below (c : Cubic) (y : Float32) : Cubic :=
  if c.p₀.y < y then
    let (_, r) := c.chopAt y
    -- for numbers far apart the first cut can be a bad guess, and a second one goes on from there
    let r := if r.p₀.y < y && r.p₁.y < y && r.p₂.y < y then (r.chopAt y).2 else r
    ⟨⟨r.p₀.x, y⟩, if r.p₁.y < y then ⟨r.p₁.x, y⟩ else r.p₁, r.p₂, c.p₃⟩
  else c

/-- The curve above y, when it ends below (the second half of `chop_cubic_in_Y`). -/
def above (c : Cubic) (y : Float32) : Cubic :=
  if y < c.p₃.y then
    let (r, _) := c.chopAt y
    ⟨c.p₀, r.p₁, if y < r.p₂.y then ⟨r.p₂.x, y⟩ else r.p₂, ⟨r.p₃.x, y⟩⟩
  else c

/-- `clipMonoCubic`: what the clip leaves of a curve that turns nowhere, neither in x nor in y. -/
def clipMonotone (clip : FRect) (cull : Bool) (c : Cubic) : List Segment :=
  let (c, reverse) := if c.p₃.y < c.p₀.y then (c.reverse, true) else (c, false)
  if c.p₃.y ≤ clip.top || clip.bottom ≤ c.p₀.y then []
  else
    let c := (c.below clip.top).above clip.bottom
    let (c, reverse) := if c.p₃.x < c.p₀.x then (c.reverse, !reverse) else (c, reverse)
    let curve (c : Cubic) : Segment := .cubic (if reverse then c.reverse else c)
    if c.p₃.x ≤ clip.left then [wall clip.left c.p₀.y c.p₃.y reverse]
    else if clip.right ≤ c.p₀.x then if cull then [] else [wall clip.right c.p₀.y c.p₃.y reverse]
    else
      let (left, c) :=
        if c.p₀.x < clip.left then
          let (r, s) := c.flip.chopAt clip.left
          let (r, s) := (r.flip, s.flip)
          let p₁ : FPoint := if s.p₁.x < clip.left then ⟨clip.left, s.p₁.y⟩ else s.p₁
          ([wall clip.left r.p₀.y r.p₃.y reverse], ⟨⟨clip.left, s.p₀.y⟩, p₁, s.p₂, c.p₃⟩)
        else ([], c)
      if clip.right < c.p₃.x then
        let (r, s) := c.flip.chopAt clip.right
        let (r, s) := (r.flip, s.flip)
        let p₂ : FPoint := if clip.right < r.p₂.x then ⟨clip.right, r.p₂.y⟩ else r.p₂
        left ++ [curve ⟨r.p₀, r.p₁, p₂, ⟨clip.right, r.p₃.y⟩⟩, wall clip.right r.p₃.y s.p₃.y reverse]
      else left ++ [curve c]

/-- `SkEdgeClipper::clipCubic`. A curve with a coordinate above 2²² is a line, because binary32 can not cut it well. -/
def clip (clip : FRect) (cull : Bool) (c : Cubic) : List Segment :=
  let points := [c.p₀, c.p₁, c.p₂, c.p₃]
  if isAboveOrBelow clip points then []
  else if points.any fun p => 4194304 < p.x.abs || 4194304 < p.y.abs then clipLine clip cull c.p₀ c.p₃
  else (c.monotone.flatMap fun c => c.flip.monotone.map flip).flatMap (clipMonotone clip cull)

end Cubic

end Raster.Skia
