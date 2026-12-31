import JpegXl.VarDct

/-!
# What is done to the samples of a frame (ISO/IEC 18181-1, annex J and K.2)
-/

namespace JpegXl

/-! ## Making a channel larger -/

/-- Twice as many samples across, or down (J.2), up to a size. -/
def doubled (own : Plane) (isAcross : Bool) (size : Nat) : Plane :=
  if isAcross then .make size own.height fun x y =>
      let i := Int.ofNat (x / 2)
      0.75 * own.near i y + 0.25 * own.near (if x % 2 = 0 then i - 1 else i + 1) y
  else .make own.width size fun x y =>
      let i := Int.ofNat (y / 2)
      0.75 * own.near x i + 0.25 * own.near x (if y % 2 = 0 then i - 1 else i + 1)

/-- Makes a channel with fewer samples as large as the others (J.2). -/
def enlarged (own : Plane) (shift : Nat × Nat) (width height : Nat) : Plane :=
  let own := if shift.1 = 1 then doubled own true width else own
  if shift.2 = 1 then doubled own false height else own

/-- `k` times as many samples across and down (K.2), up to a size. `weights` has the numbers for the upper left quarter. -/
def upsampled (own : Plane) (k : Nat) (weights : Array Float) (width height : Nat) : Plane :=
  if k ≤ 1 then own.cut width height else
  -- For each of the k × k places 25 weights.
  let all : FloatArray := (List.range (k * k)).foldl (init := .emptyWithCapacity (25 * k * k)) fun all p =>
    let (kx, ky) := (p % k, p / k)
    (List.range 25).foldl (init := all) fun all q =>
      let (ix, iy) := (q % 5, q / 5)
      let j := if ky < k / 2 then iy + 5 * ky else 4 - iy + 5 * (k - 1 - ky)
      let i := if kx < k / 2 then ix + 5 * kx else 4 - ix + 5 * (k - 1 - kx)
      let (y, x) := (min i j, max i j)
      all.push (weights.getD (5 * k * y / 2 - y * (y - 1) / 2 + x - y) 0)
  .make width height fun x y =>
    let (px, py) := (Int.ofNat (x / k), Int.ofNat (y / k))
    let first := 25 * (y % k * k + x % k)
    let start := own.near px py
    let (sum, least, most) := (25 : Nat).fold (init := ((0 : Float), start, start)) fun q _ (sum, least, most) =>
      let v := own.near (px + Int.ofNat (q % 5) - 2) (py + Int.ofNat (q / 5) - 2)
      (sum + v * all.at_ (first + q), if v < least then v else least, if v > most then v else most)
    if sum < least then least else if sum > most then most else sum

/-- The same for a factor up to 64, by eight times first (L.4). -/
def Image.enlarge (image : Image) (own : Plane) (factor width height : Nat) : Plane :=
  let once (own : Plane) (k width height : Nat) : Plane := upsampled own k (image.weights.getD (Nat.log2 k - 1) #[]) width height
  if factor ≤ 8 then once own factor width height
  else once (once own 8 (8 * own.width) (8 * own.height)) (factor / 8) width height

/-! ## The two filters -/

/-- J.3 -/
def Plane.sharpened (own : Plane) (weights : Float × Float) : Plane :=
  let all := 1 + 4 * weights.1 + 4 * weights.2
  let (a, b, c) := (1 / all, weights.1 / all, weights.2 / all)
  .make own.width own.height fun x y =>
    let (x, y) := (Int.ofNat x, Int.ofNat y)
    a * own.near x y + b * (own.near (x - 1) y + own.near (x + 1) y + own.near x (y - 1) + own.near x (y + 1)) +
      c * (own.near (x - 1) (y - 1) + own.near (x + 1) (y - 1) + own.near (x - 1) (y + 1) + own.near (x + 1) (y + 1))

/-- The places around a sample that the first round looks at, and the others (J.4.4). -/
def farPlaces : List (Int × Int) := [(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1), (1, -1), (1, 1), (-1, 1), (-1, -1), (-2, 0), (2, 0), (0, 2), (0, -2)]
def nearPlaces : List (Int × Int) := [(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1)]

/-- One round of the edge-preserving filter (J.4.2 to J.4.4). `sigma` is for each block of 8 × 8 samples. -/
def smoothedOnce (r : Restoration) (round : Nat) (sigma : Nat → Nat → Float) (planes : Array Plane) : Array Plane :=
  let p (c : Nat) : Plane := planes.getD c default
  let (p0, p1, p2) := (p 0, p 1, p 2)
  let (s0, s1, s2) := (r.scales.getD 0 0, r.scales.getD 1 0, r.scales.getD 2 0)
  let (width, height) := (p0.width, p0.height)
  let step := 1.65 * (match round with | 0 => r.firstScale | 1 => 1 | _ => r.lastScale) * 4 * (1 - Float.sqrt 0.5)
  let places := if round = 0 then farPlaces else nearPlaces
  let off (x y dx dy : Int) : Float :=
    (p0.near x y - p0.near (x + dx) (y + dy)).abs * s0 + (p1.near x y - p1.near (x + dx) (y + dy)).abs * s1 + (p2.near x y - p2.near (x + dx) (y + dy)).abs * s2
  let distance (x y dx dy : Int) : Float :=
    if round = 2 then off x y dx dy else off x y dx dy + off (x - 1) y dx dy + off (x + 1) y dx dy + off x (y - 1) dx dy + off x (y + 1) dx dy
  let (a, b, c) := height.fold (init := (FloatArray.emptyWithCapacity (width * height), FloatArray.emptyWithCapacity (width * height), FloatArray.emptyWithCapacity (width * height)))
    fun y _ all => width.fold (init := all) fun x _ (a, b, c) =>
      let s := sigma (x / 8) (y / 8)
      if s < 0.3 then (a.push (p0.at_ x y), b.push (p1.at_ x y), c.push (p2.at_ x y)) else
      let isBorder := x % 8 = 0 || x % 8 = 7 || y % 8 = 0 || y % 8 = 7
      let scale := step / s * if isBorder then r.borderFactor else 1
      let (px, py) := (Int.ofNat x, Int.ofNat y)
      let (w, sa, sb, sc) := places.foldl (init := ((0 : Float), (0 : Float), (0 : Float), (0 : Float))) fun (w, sa, sb, sc) (dx, dy) =>
        let v := 1 - distance px py dx dy * scale
        if v ≤ 0 then (w, sa, sb, sc) else
        (w + v, sa + v * p0.near (px + dx) (py + dy), sb + v * p1.near (px + dx) (py + dy), sc + v * p2.near (px + dx) (py + dy))
      (a.push (sa / w), b.push (sb / w), c.push (sc / w))
  #[{ width, height, samples := a }, { width, height, samples := b }, { width, height, samples := c }]

/-- All filters of a frame (J.1). `sigma` is what the edge-preserving one uses for a block. -/
def Restoration.apply (own : Restoration) (sigma : Nat → Nat → Float) (planes : Array Plane) : Array Plane :=
  let planes := if own.hasGabor then planes.mapIdx fun c p => p.sharpened (own.gabor.getD c (0, 0)) else planes
  let planes := if own.rounds = 3 then smoothedOnce own 0 sigma planes else planes
  let planes := if own.rounds = 0 then planes else smoothedOnce own 1 sigma planes
  if 2 ≤ own.rounds then smoothedOnce own 2 sigma planes else planes

end JpegXl
