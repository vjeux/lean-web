import Pdf.Graphics.Geometry

/-!
# Shapes that are cut along straight lines

A redaction takes the content of its regions out of a document, and what lies beside them stays (ISO 32000-2, 12.5.6.23). So a filled shape loses a part, and a line
that is drawn ends where a region begins. Everything here is exact for straight lines, and curves are the lines that a fill takes for them
(10.7.2).

A region is what some polygons without a bend inwards have together, each by its corners. The sides of such a polygon have all of it on one
side, so what is outside lies beyond one of them.
-/

namespace Pdf.Cutting

open Raster (Point)

/-- A half of the plane: the points at which `a x + b y` is at least `c`. -/
structure Half where
  a : Rat
  b : Rat
  c : Rat
deriving Repr, DecidableEq

def Half.at' (half : Half) (p : Point) : Rat := half.a * p.x + half.b * p.y - half.c

/-- What lies ahead of a point in a direction. -/
def Half.ahead (p way : Point) : Half := ⟨way.x, way.y, way.x * p.x + way.y * p.y⟩

/-- The other side of the same line. -/
def Half.beyond (half : Half) : Half := ⟨-half.a, -half.b, -half.c⟩

/-- A polygon without a bend inwards, as the halves that have all of it. Its corners can go around it in either direction. -/
def halvesOf (corners : List Point) : List Half :=
  let sides := corners.zip (corners.drop 1 ++ corners.take 1)
  let area : Rat := (sides.map fun (p, q) => p.x * q.y - q.x * p.y).sum
  let sign : Rat := if area < 0 then -1 else 1
  sides.filterMap fun (p, q) =>
    let (dx, dy) := (q.x - p.x, q.y - p.y)
    if dx = 0 && dy = 0 then none else some ⟨-sign * dy, sign * dx, sign * (p.y * dx - p.x * dy)⟩

/-- Twice the area of a closed line, below 0 for one that goes around with the clock. -/
def area (corners : List Point) : Rat := ((corners.zip (corners.drop 1 ++ corners.take 1)).map fun (p, q) => p.x * q.y - q.x * p.y).sum

/-- A quadrilateral as parts without a bend inwards: itself, or the two triangles on both sides of the line between its first and its third
corner or between the others, whichever lies in it. -/
def convexParts (corners : List Point) : List (List Point) := match corners with
  | [a, b, c, d] =>
    let turns (all : List Rat) : Bool := all.all (0 ≤ ·) || all.all (· ≤ 0)
    if turns [area [a, b, c], area [b, c, d], area [c, d, a], area [d, a, b]] then [corners]
    else if turns [area [a, b, c], area [a, c, d]] then [[a, b, c], [a, c, d]] else [[a, b, d], [b, c, d]]
  | _ => [corners]

/-- Where a line from one point to another crosses the edge of a half. -/
def crossing (half : Half) (p q : Point) : Point :=
  let (u, v) := (half.at' p, half.at' q)
  let t := if u = v then 0 else u / (u - v)
  ⟨p.x + t * (q.x - p.x), p.y + t * (q.y - p.y)⟩

/-- The part of a closed line that is in a half: its corners there, and one where it goes in or out. How often it goes around a point of
that half stays as it was, so the same rule tells what is inside. -/
def clipped (half : Half) (corners : List Point) : List Point :=
  (corners.zip (corners.drop 1 ++ corners.take 1)).flatMap fun (p, q) =>
    let (isIn, comesIn) := (decide (0 ≤ half.at' p), decide (0 ≤ half.at' q))
    (if isIn then [p] else []) ++ if isIn != comesIn then [crossing half p q] else []

/-- What is left of some closed lines outside of a polygon, as parts that have nothing in common: behind the first side, what is behind the
second and not the first, and so on. -/
def outside (halves : List Half) (lines : List (List Point)) : List (List (List Point)) :=
  (halves.foldl (init := (lines, ([] : List (List (List Point))))) fun (inside, out) half =>
    let keep (half : Half) : List (List Point) := (inside.map (clipped half)).filter (2 < ·.length)
    (keep half, keep half.beyond :: out)).2.reverse.filter (!·.isEmpty)

/-- Whether all of some points lie on one line. -/
def isFlat : List Point → Bool
  | [] => true
  | p :: rest => match rest.find? (· ≠ p) with
    | none => true
    | some q => rest.all fun r => (q.x - p.x) * (r.y - p.y) = (q.y - p.y) * (r.x - p.x)

/-- Whether a line from one point to another goes through the inside of a polygon. One along a side is beside it. -/
def goesThrough (halves : List Half) (p q : Point) : Bool :=
  -- The part of the line that is in all halves, in parts of its length.
  let (first, last) := halves.foldl (init := ((0 : Rat), (1 : Rat))) fun (first, last) half =>
    let (u, v) := (half.at' p, half.at' q)
    if u = v then if u ≤ 0 then (1, 0) else (first, last)
    else let t := u / (u - v); if u < v then (max first t, last) else (first, min last t)
  first < last

/-- Whether a closed line has anything in a polygon: an area, or for one without any a point of its inside. -/
def meets (region corners : List Point) : Bool :=
  let halves := halvesOf region
  if isFlat corners then (corners.zip (corners.drop 1 ++ corners.take 1)).any fun (p, q) => goesThrough halves p q
  else !isFlat (halves.foldl (fun left half => clipped half left) corners)

/-- Whether a disk has anything in a polygon: its middle is in it, or nearer to one of its sides than the disk is wide. -/
def meetsDisk (region : List Point) (p : Point) (half : Rat) : Bool :=
  (halvesOf region).all (0 < ·.at' p) || (region.zip (region.drop 1 ++ region.take 1)).any fun (a, b) =>
    let (dx, dy) := (b.x - a.x, b.y - a.y)
    let square := dx * dx + dy * dy
    -- The place on the side that is nearest.
    let t := if square = 0 then 0 else max 0 (min 1 (((p.x - a.x) * dx + (p.y - a.y) * dy) / square))
    let (x, y) := (p.x - a.x - t * dx, p.y - a.y - t * dy)
    x * x + y * y < half * half

/-- The same for several polygons, one after the other. -/
def outsideAll (regions : List (List Point)) (lines : List (List Point)) : List (List (List Point)) :=
  regions.foldl (init := [lines]) fun parts region => parts.flatMap (outside (halvesOf region))

/-- From where to where along a line, as parts of its length, a pen that reaches so far to both sides has anything in a polygon, if it has.
-/
def reached? (half : Rat) (p q : Point) (region : List Point) : Option (Rat × Rat) :=
  let (dx, dy) := (q.x - p.x, q.y - p.y)
  let square := dx * dx + dy * dy
  -- A little more than half of the width where that is no fraction on this line.
  let far := half * Function.root square * (1 + 1 / 2 ^ 200)
  let across := p.x * -dy + p.y * dx
  let inside := [Half.mk (-dy) dx (across - far), Half.mk dy (-dx) (-across - far)].foldl (fun left side => clipped side left) region
  let places := inside.map fun r => ((r.x - p.x) * dx + (r.y - p.y) * dy) / square
  match places.min?, places.max? with
  | some first, some last => if square = 0 || isFlat inside && 0 < half then none else some (first, last)
  | _, _ => none

/-- A line that a pen draws without what the pen would have in some polygons, as lines that are each connected: where one is cut it ends,
and another begins behind. `cap` is how far the pen goes beyond an end, and `meetsJoin` says that the corner of a place has something in a
polygon, so that no line goes around it. -/
def linesOutside (half cap : Rat) (regions : List (List Point)) (meetsJoin : Point → Point → Point → Bool) (corners : List Point)
    (isClosed : Bool) : List (List Point × Bool) :=
  let sides := (corners.zip (corners.drop 1 ++ if isClosed then corners.take 1 else [])).filter fun (p, q) => p ≠ q
  let bad := (sides.zip (sides.drop 1 ++ if isClosed then sides.take 1 else [])).map fun ((p, q), _, r) => meetsJoin p q r
  let count := sides.length
  let pieces : List (List (Point × Point × Bool × Bool)) := sides.mapIdx fun i (p, q) =>
    let size := Function.root ((q.x - p.x) * (q.x - p.x) + (q.y - p.y) * (q.y - p.y))
    let more := if size = 0 then 0 else cap / size
    -- A corner that can't be drawn is an end for both of its lines, which need room for their caps.
    let before := if 0 < i then bad.getD (i - 1) false else isClosed && bad.getD (count - 1) false
    let behind := bad.getD i false
    let gone := regions.filterMap (reached? half p q) |>.map fun (first, last) => (first - more, last + more)
    let gone := gone ++ (if before then [(-1, more)] else []) ++ if behind then [(1 - more, 2)] else []
    let left := gone.foldl (init := [((0 : Rat), (1 : Rat))]) fun (parts : List (Rat × Rat)) (first, last) => parts.flatMap fun (u, v) =>
      (if u < min first v then [(u, min first v)] else []) ++ if max last u < v then [(max last u, v)] else []
    let at' (t : Rat) : Point := ⟨p.x + t * (q.x - p.x), p.y + t * (q.y - p.y)⟩
    left.map fun (u, v) => (at' u, at' v, decide (0 < u) || before, decide (v < 1) || behind)
  if pieces.all fun own => own.length = 1 && own.all fun (_, _, isCut, isCut') => !isCut && !isCut' then [(corners, isClosed)]
  else
    -- A side that is gone as a whole is a cut, too: what is before it and what is behind it have nothing between them.
    let joined : List (List Point) × Bool := pieces.foldl (init := ([], true)) fun (all, wasCut) own =>
      own.foldl (init := (all, wasCut || own.isEmpty)) fun (all, wasCut) (p, q, isCut, isCut') => match all with
        | last :: others => if wasCut || isCut then ([q, p] :: all, isCut') else ((q :: last) :: others, isCut')
        | [] => ([[q, p]], isCut')
    let all := (joined.1.map List.reverse).reverse
    -- The last one goes on with the first one where nothing is cut out between them.
    match isClosed && !joined.2 && (pieces.head?.bind (·.head?)).any (fun (_, _, isCut, _) => !isCut), all, all.getLast? with
    | true, first :: _ :: _, some last => (last ++ first.drop 1, false) :: (all.drop 1).dropLast.map (·, false)
    | _, _, _ => all.map (·, false)

private theorem at'_crossing {half : Half} {p q : Point} (h : half.at' p ≠ half.at' q) : half.at' (crossing half p q) = 0 := by
  have hd : half.at' p - half.at' q ≠ 0 := by grind
  simp only [crossing, h, ite_false]
  have affine : ∀ t : Rat, half.at' ⟨p.x + t * (q.x - p.x), p.y + t * (q.y - p.y)⟩ = half.at' p + t * (half.at' q - half.at' p) := by
    intro t; simp only [Half.at']; grind
  rw [affine]
  have : half.at' p / (half.at' p - half.at' q) * (half.at' q - half.at' p) = -half.at' p := by
    have e : half.at' q - half.at' p = -(half.at' p - half.at' q) := by grind
    rw [e, Rat.mul_neg, Rat.div_mul_cancel hd]
  rw [this]; grind

/-- spec 070 FR16: what is clipped to a half lies in it. -/
theorem clipped_within (half : Half) (corners : List Point) : ∀ p ∈ clipped half corners, 0 ≤ half.at' p := by
  intro r hr
  simp only [clipped, List.mem_flatMap] at hr
  obtain ⟨⟨p, q⟩, -, hr⟩ := hr
  simp only [List.mem_append] at hr
  rcases hr with hr | hr
  · split at hr
    · rename_i h; simp only [List.mem_singleton] at hr; subst hr; simpa using h
    · simp at hr
  · split at hr
    · rename_i h
      simp only [List.mem_singleton] at hr
      subst hr
      have : half.at' p ≠ half.at' q := by intro e; rw [e] at h; simp at h
      rw [at'_crossing this]; decide
    · simp at hr

private theorem at'_beyond (half : Half) (p : Point) : half.beyond.at' p = -half.at' p := by simp only [Half.at', Half.beyond]; grind

/-- spec 070 FR16: every part that is left lies beyond one of the region's sides, so nothing of it is in the region. -/
theorem outside_beyond (halves : List Half) (lines : List (List Point)) :
    ∀ part ∈ outside halves lines, ∃ half ∈ halves, ∀ line ∈ part, ∀ p ∈ line, half.at' p ≤ 0 := by
  have goes : ∀ (own all : List Half) (inside : List (List Point)) (out : List (List (List Point))), (∀ half ∈ own, half ∈ all) →
      (∀ part ∈ out, ∃ half ∈ all, ∀ line ∈ part, ∀ p ∈ line, half.at' p ≤ 0) →
      ∀ part ∈ (own.foldl (init := (inside, out)) fun (inside, out) half =>
        let keep (half : Half) : List (List Point) := (inside.map (clipped half)).filter (2 < ·.length)
        (keep half, keep half.beyond :: out)).2, ∃ half ∈ all, ∀ line ∈ part, ∀ p ∈ line, half.at' p ≤ 0 := by
    intro own all
    induction own with
    | nil => intro inside out _ h part hp; exact h part hp
    | cons half rest ih =>
      intro inside out hown h
      refine ih _ _ (fun x hx => hown x (List.mem_cons_of_mem _ hx)) ?_
      intro part hp
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨half, hown half (List.mem_cons_self ..), ?_⟩
        intro line hl p hpl
        simp only [List.mem_filter, List.mem_map] at hl
        obtain ⟨⟨before, -, rfl⟩, -⟩ := hl
        have := clipped_within half.beyond before p hpl
        rw [at'_beyond] at this
        grind
      · exact h part hp
  intro part hp
  simp only [outside, List.mem_filter, List.mem_reverse] at hp
  exact goes halves halves lines [] (fun _ h => h) (by simp) part hp.1
end Pdf.Cutting
