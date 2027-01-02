import JpegXl.Filter

/-!
# What is drawn on a frame (ISO/IEC 18181-1, K.3 to K.5)

Pieces of other frames, curves whose color and width change along them, and noise.
-/

namespace JpegXl

/-! ## Laying samples on others (Tables F.8 and K.1) -/

/-- How new samples are laid on old ones. -/
inductive Mix where
  | none
  | replace
  | add
  /-- The new ones over the old ones by the transparency of the new ones. -/
  | over
  | addWeighted
  | multiply
deriving Repr, DecidableEq, Inhabited

/-- A sample of a new image on one of an old one. The transparency itself is mixed in ways of its own. -/
@[inline] def Mix.of (own : Mix) (isAlpha isAssociated isClamped : Bool) (old new oldAlpha newAlpha : Float) : Float :=
  let clamp (v : Float) : Float := if isClamped then max 0 (min 1 v) else v
  match own with
  | .none => old
  | .replace => new
  | .add => old + new
  | .multiply => old * clamp new
  | .addWeighted => if isAlpha then old else old + clamp newAlpha * new
  | .over =>
    let a := clamp newAlpha
    if isAlpha then oldAlpha + a * (1 - oldAlpha)
    else if isAssociated then new + old * (1 - a)
    else
      let all := oldAlpha + a * (1 - oldAlpha)
      if all == 0 then 0 else (a * new + oldAlpha * old * (1 - a)) / all

/-- Lays some channels on others, at a place. `how` says for each of them which way, with which channel of transparency, and which of both images is the new one. `alphaOf` has the old transparency for a channel, which comes from where the old samples of this
channel come from: that can be another image than that of the transparency itself. -/
def laid (old new : Array Plane) (left top : Int) (from_ : Nat × Nat) (size : Nat × Nat) (how : Nat → Mix × Option Nat × Bool × Bool) (isAssociated : Nat → Bool) (alphaOf : (channel alpha : Nat) → Plane := fun _ a => old.getD a default) : Array Plane :=
  old.mapIdx fun c own =>
    let (mix, alpha?, isClamped, isBelow) := how c
    if mix = .none then own else
    let other := new.getD c default
    let before := alpha?.elim default (alphaOf c)
    let oldAlpha (x y : Nat) : Float := match alpha? with | some _ => before.at_ x y | none => 1
    let newAlpha (x y : Nat) : Float := match alpha? with | some a => (new.getD a default).at_ x y | none => 1
    let isAlpha := alpha? = some c
    let isPremultiplied := alpha?.any isAssociated
    { own with samples := size.2.fold (init := own.samples) fun j _ all => size.1.fold (init := all) fun i _ all =>
        let (x, y) := (left + Int.ofNat i, top + Int.ofNat j)
        if x < 0 || y < 0 || own.width ≤ x || own.height ≤ y then all else
        let (x, y) := (x.toNat, y.toNat)
        let (nx, ny) := (from_.1 + i, from_.2 + j)
        let place := y * own.width + x
        let a := all.at_ place
        let b := other.at_ nx ny
        all.put place (if isBelow then mix.of isAlpha isPremultiplied isClamped b a (newAlpha nx ny) (oldAlpha x y)
          else mix.of isAlpha isPremultiplied isClamped a b (oldAlpha x y) (newAlpha nx ny)) }

/-! ## Patches (K.3) -/

structure Patch where
  source : Nat
  x0 : Nat
  y0 : Nat
  width : Nat
  height : Nat
  /-- The places, each with a way for the colors and for each extra channel: its number in Table K.1, the channel of its transparency, and whether that is cut to 0 to 1. -/
  places : Array (Int × Int × Array (Nat × Nat × Bool))
deriving Inhabited

-- From https://github.com/libjxl/jxl-rs/blob/v0.8.0/jxl/src/features/patches.rs#L374-L657
-- From https://github.com/libjxl/libjxl/blob/v0.13.0/lib/jxl/dec_patch_dictionary.cc#L31-L182
def readPatches (image : Image) (header : Header) (width height : Nat) : M (Array Patch) := do
  let own ← readCoder 10
  own.start
  let count ← own.uint 0
  within_ fun _ => count ≤ min (2 ^ 24) (width * height / 16)
  let extra := image.extra.size
  let alphas := (List.range extra).filter fun i => (image.extra.getD i default).kind matches .alpha _
  let all ← many count do
    let source ← own.uint 1
    must "K.3.1" (source < 4)
    let x0 ← own.uint 3
    let y0 ← own.uint 3
    let w := (← own.uint 2) + 1
    let h := (← own.uint 2) + 1
    let times := (← own.uint 7) + 1
    if width * height < times then throw (.limit "patches")
    let mut places := #[]
    let mut x : Int := 0
    let mut y : Int := 0
    for j in [0:times] do
      if j = 0 then
        x := Int.ofNat (← own.uint 4)
        y := Int.ofNat (← own.uint 4)
      else
        x := x + signed (← own.uint 6)
        y := y + signed (← own.uint 6)
      must "K.3.1" (0 ≤ x && 0 ≤ y && x + w ≤ width && y + h ≤ height)
      let ways ← many (extra + 1) do
        let mode ← own.uint 5
        must "K.3.1" (mode < 8)
        let count := if (← read).isBrowser then extra else alphas.length
        let alpha ← if 3 < mode && 1 < count then own.uint 8 else pure (alphas.headD 0)
        must "K.3.1" (mode ≤ 3 || alpha < extra)
        must "K.3.2" (mode ≤ 3 || header.upsampling = 1 || header.extraUpsampling.getD alpha 1 <<< (image.extra.getD alpha default).shift = header.upsampling)
        let isClamped ← if 2 < mode then pure ((← own.uint 9) != 0) else pure false
        return (mode, alpha, isClamped)
      places := places.push (x, y, ways)
    return { source, x0, y0, width := w, height := h, places }
  own.finish
  return all

/-- K.3.2 -/
def drawPatches (image : Image) (patches : Array Patch) (reference : Nat → Array Plane) (planes : Array Plane) : Array Plane :=
  patches.foldl (init := planes) fun planes patch => patch.places.foldl (init := planes) fun planes (x, y, ways) =>
    laid planes (reference patch.source) x y (patch.x0, patch.y0) (patch.width, patch.height)
      (fun c =>
        let (mode, alpha, isClamped) := ways.getD (c - 2) default
        let mix : Mix := match mode with | 0 => .none | 1 => .replace | 2 => .add | 3 => .multiply | 4 | 5 => .over | _ => .addWeighted
        (mix, if 3 < mode then some (3 + alpha) else none, isClamped, mode = 5 || mode = 7))
      fun c => (image.extra.getD (c - 3) default).kind matches .alpha true

/-! ## Splines (K.4) -/

structure Spline where
  points : Array (Float × Float)
  /-- The 32 coefficients of X, Y, B and of the width along the curve. -/
  x : FloatArray
  y : FloatArray
  b : FloatArray
  sigma : FloatArray
deriving Inhabited

def readSplines (correlation : Correlation) (width height : Nat) : M (Array Spline) := do
  let own ← readCoder 6
  own.start
  let count := (← own.uint 2) + 1
  within_ fun _ => count ≤ min (2 ^ 24) (width * height / 4)
  let mut starts : Array (Int × Int) := #[]
  for i in [0:count] do
    let x ← own.uint 1
    let y ← own.uint 1
    let (a, b) := starts.back?.getD (0, 0)
    starts := starts.push (if i = 0 then (Int.ofNat x, Int.ofNat y) else (a + signed x, b + signed y))
  let adjust := signed (← own.uint 0)
  let quant : Float := if 0 ≤ adjust then 1 + Float.ofInt adjust / 8 else 1 / (1 - Float.ofInt adjust / 8)
  let mut all := #[]
  let mut total := 0
  let mut distance := 0
  let mut reached := 0
  for (x0, y0) in starts do
    let more ← own.uint 3
    total := total + more + 1
    within_ fun _ => total ≤ min (2 ^ 20) (width * height / 2)
    let mut points : Array (Int × Int) := #[(x0, y0)]
    let mut delta : Int × Int := (0, 0)
    for _ in [0:more] do
      let dx := signed (← own.uint 4)
      let dy := signed (← own.uint 4)
      delta := (delta.1 + dx, delta.2 + dy)
      distance := distance + delta.1.natAbs + delta.2.natAbs
      let (a, b) := points.back?.getD (0, 0)
      must "K.4.1" (delta ≠ (0, 0))
      points := points.push (a + delta.1, b + delta.2)
    let numbers : M (Array Int) := many 32 do return signed (← own.uint 5)
    let line (all : Array Int) (scale : Float) : FloatArray := ⟨all.map fun n => Float.ofInt n * scale / quant⟩
    let (qx, qy, qb, qs) := (← numbers, ← numbers, ← numbers, ← numbers)
    let (x, y, b, sigma) := (line qx 0.0042, line qy 0.075, line qb 0.07, line qs 0.3333)
    -- How many samples it can change at most, by whole numbers: |n| ÷ quant, upwards.
    let up (n : Int) : Nat := let n := n.natAbs; if 0 ≤ adjust then ceilDiv (8 * n) (8 + adjust.natAbs) else ceilDiv (n * (8 + adjust.natAbs)) 8
    let sum (all : Array Int) : Nat := all.foldl (fun sum n => sum + up n) 0
    let whole (k : Float) : Nat := k.abs.ceil.toUInt64.toNat
    let color := max (sum qx + whole correlation.x * sum qy) (max (sum qy) (sum qb + whole correlation.b * sum qy))
    let log := max 1 (ceilLog2 (1 + color))
    reached := reached + (qs.foldl (fun sum n => let w := max 1 (up n); sum + w * w * log) 0) * distance
    within_ fun level => let (each, more, most) := level.reach; reached ≤ min (each * width * height + more) most
    let mix (c : FloatArray) (k : Float) : FloatArray := (32 : Nat).fold (init := c) fun i _ c => c.add i (k * y.at_ i)
    all := all.push { points := points.map fun (a, b) => (Float.ofInt a, Float.ofInt b), x := mix x correlation.x, y, b := mix b correlation.b, sigma }
  own.finish
  return all

/-- `ContinuousIDCT` for several rows of coefficients at once. The cosines of all multiples of an angle follow from that of the angle. -/
def along (t : Float) (rows : List FloatArray) : List Float :=
  let c := Raster.Elementary.cos (Real.pi / 32 * (t + 0.5))
  let cosines : FloatArray := ((List.range 30).foldl (init := ((FloatArray.empty.push 1).push c, (1 : Float), c)) fun (all, a, b) _ =>
    let next := 2 * c * b - a
    (all.push next, b, next)).1
  rows.map fun row => (31 : Nat).fold (init := row.at_ 0) fun k _ sum => sum + Float.sqrt 2 * row.at_ (k + 1) * cosines.at_ (k + 1)

/-- The curve through some points in steps of one sixteenth between each two (K.4.2). -/
def curve (points : Array (Float × Float)) : Array (Float × Float) :=
  let n := points.size
  if n ≤ 1 then points else
  let p (i : Nat) : Float × Float := points.getD i (0, 0)
  let beyond (a b : Float × Float) : Float × Float := (2 * a.1 - b.1, 2 * a.2 - b.2)
  let extended := #[beyond (p 0) (p 1)] ++ points ++ #[beyond (p (n - 1)) (p (n - 2))]
  let e (i : Nat) : Float × Float := extended.getD i (0, 0)
  let all := (List.range (n - 1)).foldl (init := (#[] : Array (Float × Float))) fun all i =>
    let (a, b, c, d) := (e i, e (i + 1), e (i + 2), e (i + 3))
    let knot (p q : Float × Float) : Float := ((p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)).sqrt.sqrt
    let t1 := knot a b
    let t2 := t1 + knot b c
    let t3 := t2 + knot c d
    let between (p q : Float × Float) (s t at_ : Float) : Float × Float :=
      let k := (at_ - s) / (t - s)
      (p.1 + k * (q.1 - p.1), p.2 + k * (q.2 - p.2))
    (List.range 15).foldl (init := all.push b) fun all step =>
      let k := t1 + Float.ofNat (step + 1) / 16 * (t2 - t1)
      let (a0, a1, a2) := (between a b 0 t1 k, between b c t1 t2 k, between c d t2 t3 k)
      all.push (between (between a0 a1 0 t2 k) (between a1 a2 t1 t3 k) t1 t2 k)
  all.push (p (n - 1))

/-- Points on the curve one unit apart, each with how much of a unit it stands for (K.4.2). Every step of `fuel` passes a point of the curve or adds one. -/
def spaced (all : Array (Float × Float)) : Array ((Float × Float) × Float) :=
  let length := (List.range (all.size - 1)).foldl (init := (0 : Float)) fun sum i =>
    let (p, q) := (all.getD i (0, 0), all.getD (i + 1) (0, 0))
    sum + ((p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)).sqrt
  let first := all.getD 0 (0, 0)
  go all (all.size + length.toUInt64.toNat + 4) 0 first 0 #[(first, 1)]
where
  go (all : Array (Float × Float)) : (fuel next : Nat) → (previous : Float × Float) → (gone : Float) → Array ((Float × Float) × Float) → Array ((Float × Float) × Float)
    | 0, _, _, _, out => out
    | fuel + 1, next, previous, gone, out => match all[next]? with
      | none => out.push (previous, gone)
      | some q =>
        let to := ((q.1 - previous.1) * (q.1 - previous.1) + (q.2 - previous.2) * (q.2 - previous.2)).sqrt
        if gone + to ≥ 1 then
          let k := (1 - gone) / to
          let p := (previous.1 + k * (q.1 - previous.1), previous.2 + k * (q.2 - previous.2))
          go all fuel next p 0 (out.push (p, 1))
        else go all fuel (next + 1) q (gone + to) out

/-- K.4.2. A sample so far from the curve that both error functions are 1 there gets nothing. -/
def drawSplines (splines : Array Spline) (planes : Array Plane) : Array Plane :=
  splines.foldl (init := planes) fun planes own =>
    let samples := spaced (curve own.points)
    let length := Float.ofNat samples.size - 2 + (samples.back?.map (·.2)).getD 0
    let small := Float.sqrt 0.125
    (Array.range samples.size).foldl (init := planes) fun planes i =>
      let ((px, py), d) := samples.getD i default
      let part := min 1 (Float.ofNat i / length)
      match along (31 * part) [own.x, own.y, own.b, own.sigma] with
      | [vx, vy, vb, sigma] =>
        if sigma == 0 then planes else
        let reach := 2 * (6 * sigma.abs + small)
        let (width, height) := ((planes.getD 0 default).width, (planes.getD 0 default).height)
        let least (p : Float) : Nat := let v := (p - reach).floor; if v ≤ 0 then 0 else v.toUInt64.toNat
        let most (p : Float) (size : Nat) : Nat := let v := p + reach + 2; if v ≤ 0 then 0 else min size v.toUInt64.toNat
        let (left, right, top, bottom) := (least px, most px width, least py, most py height)
        let factors := (bottom - top).fold (init := FloatArray.empty) fun j _ all => (right - left).fold (init := all) fun k _ all =>
          let (dx, dy) := (Float.ofNat (left + k) - px, Float.ofNat (top + j) - py)
          let distance := (dx * dx + dy * dy).sqrt
          let f := Real.erf ((distance / 2 + small) / sigma) - Real.erf ((distance / 2 - small) / sigma)
          all.push (d * sigma * f * f / 4)
        let draw (value : Float) (p : Plane) : Plane :=
          let samples := (bottom - top).fold (init := p.samples) fun j _ all => (right - left).fold (init := all) fun k _ all =>
            all.add ((top + j) * p.width + left + k) (value * factors.at_ (j * (right - left) + k))
          { p with samples }
        ((planes.modify 0 (draw vx)).modify 1 (draw vy)).modify 2 (draw vb)
      | _ => planes

/-! ## Noise (K.5) -/

/-- K.5.1 -/
def readNoise : M FloatArray := do return ⟨← many 8 do return Float.ofNat (← u 10) / 1024⟩

def splitMix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- The eight pairs of numbers from which a group's noise goes on. -/
def seeds (one two : UInt64) : Array (UInt64 × UInt64) :=
  let first := (splitMix (one + 0x9E3779B97F4A7C15), splitMix (two + 0x9E3779B97F4A7C15))
  ((List.range 7).foldl (init := (#[first], first)) fun (all, a, b) _ => let next := (splitMix a, splitMix b); (all.push next, next)).1

/-- One step of a pair: the number that it gives, and the pair after it. -/
@[inline] def shifted (a b : UInt64) : UInt64 × UInt64 × UInt64 :=
  let c := a ^^^ (a <<< 23)
  (a + b, b, c ^^^ b ^^^ (c >>> 18) ^^^ (b >>> 5))

/-- Three channels of random numbers from 1 to 2 for a frame (K.5.2), group by group. -/
def random (width height group : Nat) (seed : UInt64) : Array Plane :=
  let start : Array Plane := .replicate 3 (.empty width height)
  (ceilDiv height group).fold (init := start) fun gy _ all => (ceilDiv width group).fold (init := all) fun gx _ all =>
    let (x0, y0) := (gx * group, gy * group)
    let (w, h) := (min group (width - x0), min group (height - y0))
    let state := seeds seed ((x0.toUInt64 <<< 32) + y0.toUInt64)
    ((List.range 3).foldl (init := (all, state)) fun (all, state) c => h.fold (init := (all, state)) fun y _ (all, state) =>
      (ceilDiv w 16).fold (init := (all, state)) fun s _ (all, state) =>
        let steps := state.map fun (a, b) => shifted a b
        let state := steps.map (·.2)
        let fill (p : Plane) : Plane :=
          let samples := (min 16 (w - 16 * s)).fold (init := p.samples) fun j _ out =>
            let batch : UInt64 := (steps.getD (j / 2) default).1
            let bits : UInt32 := if j % 2 = 0 then batch.toUInt32 else (batch >>> 32).toUInt32
            out.put ((y0 + y) * width + x0 + 16 * s + j) ((1 : Float) + (bits >>> 9).toFloat / 8388608)
          { p with samples }
        (all.modify c fill, state)).1

/-- K.5.2 -/
def drawNoise (levels : FloatArray) (correlation : Correlation) (group : Nat) (seed : UInt64) (planes : Array Plane) : Array Plane :=
  let p (c : Nat) : Plane := planes.getD c default
  let (width, height) := ((p 0).width, (p 0).height)
  let noise := (random width height group seed).map fun own => Plane.make width height fun x y =>
    let sum := (25 : Nat).fold (init := (0 : Float)) fun q _ sum => sum + own.near (Int.ofNat x + Int.ofNat (q % 5) - 2) (Int.ofNat y + Int.ofNat (q / 5) - 2)
    0.22 * (0.16 * sum - 4 * own.at_ x y)
  let strength (v : Float) : Float :=
    let v := max 0 (v * 6)
    let (i, part) := if v ≥ 7 then (6, 1) else (v.floor.toUInt64.toNat, v - v.floor)
    max 0 (min 1 (levels.at_ i * (1 - part) + levels.at_ (i + 1) * part))
  let sums (x y : Nat) : Float × Float :=
    let (a, b) := ((p 0).at_ x y, (p 1).at_ x y)
    let (r, g) := (strength ((b + a) / 2), strength ((b - a) / 2))
    let n (c : Nat) : Float := (noise.getD c default).at_ x y
    ((n 0 / 128 + 127 / 128 * n 2) * r, (n 1 / 128 + 127 / 128 * n 2) * g)
  let first := Plane.make width height fun x y => let (r, g) := sums x y; (p 0).at_ x y + correlation.x * (r + g) + r - g
  let second := Plane.make width height fun x y => let (r, g) := sums x y; (p 1).at_ x y + r + g
  let third := Plane.make width height fun x y => let (r, g) := sums x y; (p 2).at_ x y + correlation.b * (r + g)
  ((planes.setIfInBounds 0 first).setIfInBounds 1 second).setIfInBounds 2 third

end JpegXl
