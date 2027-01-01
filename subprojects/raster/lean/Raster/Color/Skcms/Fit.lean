import Raster.Color.Skcms.Transform

/-!
# A table as a formula, as skcms makes it

Colors can only go to a device whose curves are functions that have an inverse. For one with tables skcms looks for a function that is near them (`skcms_ApproximateCurve`): the first points give its straight part, and the rest of its numbers come from eight steps of Gauss and
Newton on the inverse of the table. This follows `skcms.cc` in the revision of Chromium 159.0.8154.112.

The browser itself never asks for it. The values that skcms publishes beside its test profiles do, and so they are held to all that it says of a profile.

Converted from Skia at milestone 159, from this file:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/modules/skcms/skcms.cc>
-/

namespace Raster.Skcms

/-- ∞ -/
def most : Float32 := .ofBits 0x7f800000

namespace Fit

/-- `fit_linear`: through how many points from the first one a line goes that is never farther from one than `off`, its slope, and the last of these places. -/
def line (c : Curve) (count : Nat) (off : Float32) : Nat × Float32 × Float32 :=
  let step : Float32 := 1 / (count - 1).toFloat32
  let rec go : (fuel i points : Nat) → (slope low high : Float32) → Nat × Float32
    | 0, _, points, slope, _, _ => (points, slope)
    | fuel + 1, i, points, slope, low, high =>
      let x := i.toFloat32 * step
      let y := c.value x
      let (highest, lowest) := ((y + off - 0) / x, (y - off - 0) / x)
      if highest < low || high < lowest then (points, slope) else
        let (high, low) := (smaller high highest, larger low lowest)
        let own := (y - 0) / x
        if low ≤ own && own ≤ high then go fuel (i + 1) (i + 1) own low high else go fuel (i + 1) points slope low high
  let (points, slope) := go (count - 1) 1 1 0 (-most) most
  (points, slope, (points - 1).toFloat32 * step)

/-- `rg_nonlinear`: how far a place is from where the function takes its value, and how that changes with g, a and b. -/
def residual (c : Curve) (t : Transfer) (x : Float32) : Float32 × Float32 × Float32 × Float32 :=
  let y := c.value x
  let v := larger (t.a * y + t.b) 0
  let w := t.a * t.d + t.b
  let (pv, pw) := (powAlone v t.g, powAlone w t.g)
  let (qv, qw) := (powAlone v (t.g - 1), powAlone w (t.g - 1))
  (x - (pv - pw + t.c * t.d + t.f), log v * pv - log w * pw, y * t.g * qv - t.d * t.g * qw, t.g * qv - t.g * qw)

/-- `gauss_newton_step`, for `count` places from `start` on -/
def step? (c : Curve) (t : Transfer) (start step : Float32) (count : Nat) : Option Transfer := do
  let zero : Matrix := .of 0 0 0 0 0 0 0 0 0
  let (m, r, s, u) := count.fold (init := (zero, (0 : Float32), (0 : Float32), (0 : Float32))) fun i _ (m, r, s, u) =>
    let (off, g, a, b) := residual c t (start + i.toFloat32 * step)
    let row (v : Row) (p : Float32) : Row := ⟨v.a + p * g, v.b + p * a, v.c + p * b, 0⟩
    (⟨row m.x g, row m.y a, row m.z b⟩, r + g * off, s + a * off, u + b * off)
  -- A number of which nothing depends stays as it is.
  let isIdle (k : Nat) : Bool := ([0, 1, 2].map fun i => [m.numbers[3 * i + k]?.getD 0, m.numbers[3 * k + i]?.getD 0]).all (·.all (· == 0))
  let m : Matrix := ⟨if isIdle 0 then { m.x with a := 1 } else m.x, if isIdle 1 then { m.y with b := 1 } else m.y, if isIdle 2 then { m.z with c := 1 } else m.z⟩
  let (g, a, b) := (← m.inverse?).applied (r, s, u)
  let t := { t with g := t.g + g, a := t.a + a, b := t.b + b }
  guard (isFinite t.g && isFinite t.a && isFinite t.b)
  return t

/-- `fixup_tf`: both parts meet. -/
def joined? (t : Transfer) : Option Transfer := do
  guard !(t.a < 0)
  let t := if t.a * t.d + t.b < 0 then { t with b := -t.a * t.d } else t
  let t := { t with e := t.c * t.d + t.f - powAlone (t.a * t.d + t.b) t.g }
  guard (isFinite t.e)
  return t

/-- `max_roundtrip_error_checked` -/
def errorOf (c : Curve) (back : Transfer) : Float32 := match back.invert?.filter (·.kind = .srgbish) with
  | none => most
  | some t => match t.invert? with
    | none => most
    | some again => c.farthest again

/-- `fit_nonlinear`, for the points from `start` on -/
def curve? (c : Curve) (start count : Nat) (t : Transfer) : Option Transfer := do
  let t ← joined? t
  let step : Float32 := 1 / (count - 1).toFloat32
  let error := errorOf c t
  let rec go : Nat → Transfer → Transfer → Float32 → Transfer × Float32
    | 0, _, best, error => (best, error)
    | n + 1, t, best, error => match (step? c t (start.toFloat32 * step) step (count - start)).bind joined? with
      | none => (best, error)
      | some t => let own := errorOf c t; if own < error then go n t t own else go n t best error
  let (best, error) := go 8 t t error
  guard (isFinite error)
  return best

end Fit

/-- `skcms_ApproximateCurve`: the function that is nearest to a table, and how far they are from each other at most. -/
def Curve.near? (c : Curve) : Option (Transfer × Float32) := do
  let count := c.count
  guard (2 ≤ count && count ≤ Read.mostValues)
  let step : Float32 := 1 / (count - 1).toFloat32
  let one (off : Float32) : Option (Transfer × Float32) := do
    let (points, slope, d) := Fit.line c count off
    let t ←
      if points = count then some { g := 1, a := slope, b := 0 }
      else if points = count - 1 then
        let (y, z) := (c.value ((count - 1).toFloat32 * step), c.value ((count - 2).toFloat32 * step))
        let a := (y - z) / step
        some { g := 1, a, b := z - a * (count - 2).toFloat32 * step, c := slope, d }
      else do
        let x := ((points + count) / 2).toFloat32 / (count - 1).toFloat32
        let g := log2 (c.value x) / log2 x
        let first : Transfer := { g, a := 1, b := 0, c := slope, d, e := slope * d + 0 - powAlone (1 * d + 0) g }
        (← Fit.curve? c points count (← first.invert?)).invert?
    guard (t.kind = .srgbish)
    return (t, c.farthest (← t.invert?))
  ([1.5 / 65535, 1 / 512] : List Float32).foldl (init := none) fun best off => match best, (one off).filter (·.2 < most) with
    | some (t, error), some (u, own) => if own < error then some (u, own) else some (t, error)
    | none, some own => some own
    | best, none => best

/-- `skcms_MakeUsableAsDestination`: the profile with functions in the place of its curves, where it has to have them; none where there is no way to this device. -/
def Profile.target (p : Profile) (hasTables : Bool := true) : Option Profile := do
  if hasTables && p.backward?.isSome then return p
  discard ((← p.toXyz?).inverse?)
  let (r, g, b) ← p.curves?
  let of (c : Curve) : Option Curve := match c with
    | .function t => if t.invert?.isSome then some c else none
    | .table _ => c.near?.map (.function ·.1)
  return { p with curves? := some (← of r, ← of g, ← of b), backward? := none }

/-- `skcms_MakeUsableAsDestinationWithSingleCurve`: the one of the three functions that is nearest to all curves. -/
def Profile.single? (p : Profile) : Option Transfer := do
  let (r, g, b) ← (← p.target false).curves?
  let (r₀, g₀, b₀) ← p.curves?
  let errorOf (c : Curve) : Option (Transfer × Float32) := do
    let .function t := c | none
    let back ← t.invert?
    return (t, larger (larger (larger 0 (r₀.farthest back)) (g₀.farthest back)) (b₀.farthest back))
  let all := [← errorOf r, ← errorOf g, ← errorOf b]
  let best := all.foldl (init := ((← all.head?).1, most)) fun (t, error) (u, own) => if own < error then (u, own) else (t, error)
  return best.1

end Raster.Skcms
