import Raster.Color.Qcms.Profile

/-!
# From a profile to sRGB, as qcms does it

There are three ways (`transform_create` in `transform.rs` of Firefox 162.0.2):

* a profile with tables is asked for the colors of a grid, 33 along each axis for three numbers and 17 for four, and a picture gets what is between these (`chain.rs`, `transform_precacheLUT_float`);
* one with curves and a matrix goes through a table for each channel, the matrix, and a table with 8,192 steps for the way back;
* one for gray goes through its curve and the same steps.

The intent that a file asks for counts for nothing. Everything goes to sRGB here (`Profile.srgb`), which is what Firefox takes where a screen has no profile, and what a canvas is in.

Converted from qcms in Firefox 162.0.2, from these files:

* <https://github.com/mozilla-firefox/firefox/blob/FIREFOX_162_0_2_RELEASE/gfx/qcms/src/chain.rs>
* <https://github.com/mozilla-firefox/firefox/blob/FIREFOX_162_0_2_RELEASE/gfx/qcms/src/transform.rs>
* <https://github.com/mozilla-firefox/firefox/blob/FIREFOX_162_0_2_RELEASE/gfx/qcms/src/transform_avx.rs>
* <https://github.com/mozilla-firefox/firefox/blob/FIREFOX_162_0_2_RELEASE/gfx/qcms/src/transform_sse2.rs>
-/

namespace Raster.Qcms

/-- Three numbers, for red, green and blue, or X, Y and Z, or L*, a* and b*. -/
abbrev Three := Float32 × Float32 × Float32

def Three.map (f : Float32 → Float32) (v : Three) : Three := (f v.1, f v.2.1, f v.2.2)

@[inline] def lerp (a b t : Float32) : Float32 := a * (1 - t) + b * t

/-! ## The steps through the tables of a profile -/

namespace Chain

/-- A step of a chain, with the tables that it needs (`ModularTransform`). -/
inductive Step where
  /-- `GammaTable`: each channel by its curve at 256 places. -/
  | curves (r g b : Array Float32)
  /-- `MatrixTransform` and `MatrixTranslate` -/
  | matrix (m : Matrix) (more? : Option (List Float32))
  /-- `ClutOnly` -/
  | grid (values : Array Float32) (count : Nat)
  /-- `Clut3x3`, with the matrix of `lutType` in front of it -/
  | older (tables : OlderTables)
  /-- `LABtoXYZ` -/
  | labToXyz
  /-- `GammaLut`, for all three channels -/
  | back (table : Array UInt16)

/-- The step through the curves of a profile. -/
def Step.ofCurves (all : List Curve) : Step := .curves (all.getD 0 default).light (all.getD 1 default).light (all.getD 2 default).light

def turned (m : Matrix) (more? : Option (List Float32)) : Three → Three := fun (x, y, z) =>
  let row (r : Nat) : Float32 :=
    let v := m.at_ r 0 * x + m.at_ r 1 * y + m.at_ r 2 * z
    clamp (match more? with | none => v | some more => v + more.getD r 0)
  (row 0, row 1, row 2)

/-- The places of both neighbors on an axis with so many, and the part between them. -/
def cellOf (x : Float32) (count : Nat) : Nat × Nat × Float32 :=
  let place := x * (count - 1).toFloat32
  let low := place.floor
  (low.toUInt32.toNat, place.ceil.toUInt32.toNat, place - low)

/-- What a table with three axes, or four, has for a color, by halves: the first axis first. -/
def looked (values : Array Float32) (strides : List Nat) (cells : List (Nat × Nat × Float32)) (k : Nat) : Float32 :=
  go (strides.zip cells).reverse 0
where
  go : List (Nat × Nat × Nat × Float32) → (place : Nat) → Float32
    | [], place => values[3 * place + k]?.getD 0
    | (stride, low, high, t) :: rest, place => lerp (go rest (place + low * stride)) (go rest (place + high * stride)) t

def table (values : Array Float32) (strides : List Nat) (cells : List (Nat × Nat × Float32)) : Three := (looked values strides cells 0, looked values strides cells 1, looked values strides cells 2)

def grid (values : Array Float32) (count : Nat) : Three → Three := fun (x, y, z) =>
  (table values [count * count, count, 1] [cellOf x count, cellOf y count, cellOf z count]).map clamp

def older (t : OlderTables) : Three → Three := fun v =>
  let (x, y, z) := turned t.matrix none v
  let cell (k : Nat) (x : Float32) : Nat × Nat × Float32 := cellOf (betweenFloats x (t.first.getD k #[])) t.grid
  let own := table t.values [t.grid * t.grid, t.grid, 1] [cell 0 x, cell 1 y, cell 2 z]
  let last (k : Nat) (x : Float32) : Float32 := clamp (betweenFloats x (t.last.getD k #[]))
  (last 0 own.1, last 1 own.2.1, last 2 own.2.2)

/-- `Clut4x3`, where the matrix doesn't count -/
def ofInk (t : OlderTables) (c m y k : Float32) : Three :=
  let cell (k : Nat) (x : Float32) : Nat × Nat × Float32 := cellOf (betweenFloats x (t.first.getD k #[])) t.grid
  let own := table t.values [t.grid * t.grid * t.grid, t.grid * t.grid, t.grid, 1] [cell 0 c, cell 1 m, cell 2 y, cell 3 k]
  let last (k : Nat) (x : Float32) : Float32 := clamp (betweenFloats x (t.last.getD k #[]))
  (last 0 own.1, last 1 own.2.1, last 2 own.2.2)

/-- `modular_transform_create_mAB`; none where the grid isn't as long along all axes, or where the table is missing. -/
def newer? (t : NewerTables) : Option (List Step) := do
  let first ← if t.a.isEmpty then some [] else do
    let values ← t.values
    guard (t.grid.all (· = t.grid.headD 0))
    some [.ofCurves t.a, .grid values (t.grid.headD 0)]
  let middle : List Step := if t.m.isEmpty then [] else [.ofCurves t.m, .matrix t.matrix (some t.more)]
  return first ++ middle ++ [.ofCurves t.b]

/-- What X, Y and Z are divided by, so that they are below 1. -/
def most : Float := 1 + 32767 / 32768

def labToXyz : Three → Three := fun (l, a, b) =>
  let y := (l * 100 + 16) / 116
  let back (t : Float32) : Float32 := if t ≤ 24 / 116 then 108 / 841 * (t - 16 / 116) else t * t * t
  let part (v : Float32) : Float32 := narrow (widen v / most)
  (part (back (y + 0.002 * (a * 255 - 128)) * 0.9642), part (back y * 1), part (back (y - 0.005 * (b * 255 - 128)) * 0.8249))

def Step.run : Step → Three → Three
  | .curves r g b, v => (clamp (betweenFloats v.1 r), clamp (betweenFloats v.2.1 g), clamp (betweenFloats v.2.2 b))
  | .matrix m more?, v => turned m more? v
  | .grid values count, v => Chain.grid values count v
  | .older t, v => Chain.older t v
  | .labToXyz, v => Chain.labToXyz v
  | .back table, v => v.map fun x => clamp (between (widen x) table)

/-- All steps, one after the other. -/
def run (steps : List Step) (v : Three) : Three := steps.foldl (fun v step => step.run v) v

/-- `modular_transform_create_output` for sRGB, whose inverse functions are tables of 1,024 numbers here (`GammaLut`) -/
def toSrgb : Thunk (List Step) := Thunk.mk fun _ =>
  let scale : Matrix := .of fun r c => if r = c then 1.9999695 else 0
  [.matrix ((Profile.srgb.get.colorants.inverse?).getD {}) none, .matrix scale none, .back ((Curve.srgb.get.backwards?).getD #[])]

/-- From a profile with three channels to sRGB (`modular_transform_create`); none where there is no way. -/
def rgb? (p : Profile) : Option (List Step) := do
  let first ← match p.older?, p.newer? with
    | some t, _ => if t.inputs = 4 then none else some [.older t]
    | none, some t => newer? t
    | none, none => do
      let (r, g, b) ← p.curves?
      let part : Matrix := .of fun r c => if r = c then 1 / 1.9999695 else 0
      some [.ofCurves [r, g, b], .matrix part none, .matrix p.colorants none]
  return first ++ (if p.isLab then [.labToXyz] else []) ++ toSrgb.get

/-- From one with four. -/
def ink? (p : Profile) : Option (Float32 → Float32 → Float32 → Float32 → Three) := do
  let t ← p.older?
  guard (t.inputs = 4)
  let last := (if p.isLab then [Step.labToXyz] else []) ++ toSrgb.get
  return fun c m y k => run last (ofInk t c m y k)

end Chain

/-! ## Pixels -/

/-- `clamp_u8` of 255 times a number. -/
@[inline] def toByte (x : Float32) : UInt8 := (x * 255 + 0.5).toUInt8

/-- `tetra_interp`: a color between four corners of a cell, which has six parts of this form. -/
def tetrahedral (values : Array Float32) (count start : Nat) (x y z : Nat × Nat × Float32) : Three :=
  let at_ (a b c k : Nat) : Float32 := values[start + (a * count * count + b * count + c) * 3 + k]?.getD 0
  let ((x0, x1, rx), (y0, y1, ry), (z0, z1, rz)) := (x, y, z)
  let of (k : Nat) : Float32 :=
    let c0 := at_ x0 y0 z0 k
    let (c1, c2, c3) :=
      if ry ≤ rx then
        if rz ≤ ry then (at_ x1 y0 z0 k - c0, at_ x1 y1 z0 k - at_ x1 y0 z0 k, at_ x1 y1 z1 k - at_ x1 y1 z0 k)
        else if rz ≤ rx then (at_ x1 y0 z0 k - c0, at_ x1 y1 z1 k - at_ x1 y0 z1 k, at_ x1 y0 z1 k - at_ x1 y0 z0 k)
        else (at_ x1 y0 z1 k - at_ x0 y0 z1 k, at_ x1 y1 z1 k - at_ x1 y0 z1 k, at_ x0 y0 z1 k - c0)
      else if rz ≤ rx then (at_ x1 y1 z0 k - at_ x0 y1 z0 k, at_ x0 y1 z0 k - c0, at_ x1 y1 z1 k - at_ x1 y1 z0 k)
      else if rz ≤ ry then (at_ x1 y1 z1 k - at_ x0 y1 z1 k, at_ x0 y1 z0 k - c0, at_ x0 y1 z1 k - at_ x0 y1 z0 k)
      else (at_ x1 y1 z1 k - at_ x0 y1 z1 k, at_ x0 y1 z1 k - at_ x0 y0 z1 k, at_ x0 y0 z1 k - c0)
    c0 + c1 * rx + c2 * ry + c3 * rz
  (of 0, of 1, of 2)

/-- The place of a byte on an axis with so many, as `qcms_transform_data_tetra_clut_template` has it. -/
def placeOf (count : Nat) (v : UInt8) : Nat × Nat × Float32 :=
  let n := v.toNat * (count - 1)
  (n / 255, (n + 254) / 255, v.toFloat32 / 255 * (count - 1).toFloat32 - (n / 255).toFloat32)

/-- The values of a grid, one after the other. -/
def gridOf (count : Nat) (f : Float32 → Float32 → Float32 → Three) (into : Array Float32 := #[]) : Array Float32 :=
  let at_ (i : Nat) : Float32 := i.toFloat32 / (count - 1).toFloat32
  count.fold (init := into) fun x _ out => count.fold (init := out) fun y _ out => count.fold (init := out) fun z _ out => let v := f (at_ x) (at_ y) (at_ z); ((out.push v.1).push v.2.1).push v.2.2

/-- Three bytes to three bytes of sRGB; none where there is no way (`transform_create` for an input of red, green and blue). -/
def rgb? (p : Profile) : Option (UInt8 → UInt8 → UInt8 → UInt8 × UInt8 × UInt8) := do
  if p.older?.isSome || p.newer?.isSome then
    let steps ← Chain.rgb? p
    let values := gridOf 33 fun x y z => Chain.run steps (x, y, z)
    return fun r g b => let v := tetrahedral values 33 0 (placeOf 33 r) (placeOf 33 g) (placeOf 33 b); (toByte v.1, toByte v.2.1, toByte v.2.2)
  let (r, g, b) ← p.curves?
  let (red, green, blue) := (r.light, g.light, b.light)
  let m := (← Profile.srgb.get.colorants.inverse?).times p.colorants
  guard (m.rows.all (·.all (!·.isNaN)))
  let table := steps.get
  -- `qcms_transform_data_template_lut_avx`: the last two products are added first, and the place is the nearest one.
  let out (k : Nat) (x y z : Float32) : UInt8 :=
    let v := x * m.at_ k 0 + (y * m.at_ k 1 + z * m.at_ k 2)
    let v := if 0 < v then if 0.9998779296875 < v then 0.9998779296875 else v else 0
    table[(nearest (v * 8192)).toNat]?.getD 0
  return fun r g b => let (x, y, z) := (red.getD r.toNat 0, green.getD g.toNat 0, blue.getD b.toNat 0); (out 0 x y z, out 1 x y z, out 2 x y z)
where
  steps : Thunk ByteArray := Thunk.mk fun _ => Curve.srgb.get.bytes
  /-- The even one of two: `cvtps`. -/
  nearest (x : Float32) : UInt32 :=
    let low := x.floor
    let n := low.toUInt32
    if 0.5 < x - low || x - low == 0.5 && n % 2 = 1 then n + 1 else n

/-- A byte of gray to sRGB (`qcms_transform_data_gray_template_precache`). -/
def gray? (p : Profile) : Option (UInt8 → UInt8) := do
  let light := (← p.gray?).light
  let table := rgb?.steps.get
  return fun v => table[(light.getD v.toNat 0 * 8191).toUInt16.toNat]?.getD 0

/-- Four bytes of ink to sRGB (`qcms_transform_data_tetra_clut_cmyk`), where all of a byte is no ink left. -/
def ink? (p : Profile) : Option (UInt8 → UInt8 → UInt8 → UInt8 → UInt8 × UInt8 × UInt8) := do
  let way ← Chain.ink? p
  let values := (17 : Nat).fold (init := #[]) fun k _ out => gridOf 17 (fun c m y => way c m y (k.toFloat32 / 16)) out
  return fun c m y k =>
    let (low, high, t) := placeOf 17 k
    let part (k : Nat) : Three := tetrahedral values 17 (k * 17 * 17 * 17 * 3) (placeOf 17 c) (placeOf 17 m) (placeOf 17 y)
    let (a, b) := (part low, part high)
    (toByte (lerp a.1 b.1 t), toByte (lerp a.2.1 b.2.1 t), toByte (lerp a.2.2 b.2.2 t))

end Raster.Qcms
