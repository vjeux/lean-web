import Raster.Color.Lcms.Profile

/-!
# Colors through Little CMS, as WebKit asks for them

WebKit has one call for the ICC profiles of pictures: `cmsCreateTransform` from the profile to the sRGB that Little CMS makes by itself, for 8-bit colors on both sides, with the relative colorimetric intent and no flags. Little CMS doesn't send colors through the stages then: it
first looks for something faster that gives nearly the same (`cmsopt.c`), and that is what a page shows. There are four such ways: a table for each color, tables around a matrix of integers, and two kinds of grids with 33 places on each axis.

Converted from Little CMS 2.16, from these files:

* <https://github.com/mm2/Little-CMS/blob/lcms2.16/src/cmscnvrt.c>
* <https://github.com/mm2/Little-CMS/blob/lcms2.16/src/cmsopt.c>
* <https://github.com/mm2/Little-CMS/blob/lcms2.16/src/cmsxform.c>
* <https://github.com/mm2/Little-CMS/blob/lcms2.16/src/cmspack.c>
* <https://github.com/mm2/Little-CMS/blob/lcms2.16/src/cmsvirt.c>
* <https://github.com/mm2/Little-CMS/blob/lcms2.16/src/cmswtpnt.c>
-/

namespace Raster.Lcms

open Raster.Icc (code)

/-! ## sRGB -/

/-- The numbers of its curve, `Build_sRGBGamma`. -/
def srgbNumbers : Array Float := #[2.4, 1 / 1.055, 0.055 / 1.055, 1 / 12.92, 0.04045]

/-- From linear colors with these places of red, green and blue and this white to X, Y and Z under D50: `_cmsBuildRGB2XYZtransferMatrix`. -/
def toXyz? (xr yr xg yg xb yb xn yn : Float) : Option Matrix := do
  let primaries : Matrix := ⟨#[#[xr, xg, xb], #[yr, yg, yb], #[1 - xr - yr, 1 - xg - yg, 1 - xb - yb]]⟩
  let scales := (← primaries.inverse?).eval (xn / yn) 1 ((1 - xn - yn) / yn)
  let own := Matrix.of fun r c => scales.getD c 0 * primaries.at_ r c
  let cones : Matrix := ⟨#[#[0.8951, 0.2664, -0.1614], #[-0.7502, 1.7135, 0.0367], #[0.0389, -0.0685, 1.0296]]⟩
  let (source, target) := (cones.eval (xn / yn) 1 ((1 - xn - yn) / yn), cones.eval white.1 white.2.1 white.2.2)
  let cone := Matrix.of fun r c => if r = c then target.getD r 0 / source.getD r 0 else 0
  return ((← cones.inverse?).times (cone.times cones)).times own

/-- From X, Y and Z to sRGB: what `BuildRGBOutputMatrixShaper` makes of the profile of `cmsCreate_sRGBProfile`. -/
def toSrgb : Thunk (List Stage) := Thunk.mk fun _ =>
  match do (← toXyz? 0.64 0.33 0.3 0.6 0.15 0.06 0.3127 0.329).inverse? with
  | some m => [.matrix (m.rows.map (·.map (· * most))) 3 none true, .curves (Array.replicate 3 (.ofFormula (-4) srgbNumbers))]
  | none => []

/-- The whole way from a profile with red, green and blue to sRGB, where there is one: `cmsCreateExtendedTransform` and `DefaultICCintents`. -/
def stages? (p : Profile) : Option (List Stage) := do
  guard (p.space = code "RGB " && p.kind ≠ code "nmcl" && (p.isLab || p.connection = code "XYZ "))
  let own ← p.input?
  let all := (if p.isLab then own ++ [.labToXyz] else own) ++ toSrgb.get
  guard (Stage.fit all && (all.head?.map (·.inputs)) = some 3)
  return all

/-! ## Fewer stages -/

/-- `_Remove2Op` for the only two stages here that undo each other. -/
def withoutPairs : List Stage → List Stage
  | .xyzToLab :: .labToXyz :: rest => withoutPairs rest
  | s :: rest => s :: withoutPairs rest
  | [] => []

/-- `_MultiplyMatrix`: two matrices become one, and none if it changes next to nothing. It ends at the first two that can't be multiplied. -/
def multiplied : List Stage → List Stage
  | .matrix a m x true :: .matrix b n y true :: rest =>
    if x.isSome || y.isSome || m ≠ 3 || n ≠ 3 || a.size ≠ 3 || b.size ≠ 3 then .matrix a m x true :: .matrix b n y true :: rest
    else
      let own := (Matrix.mk b).times ⟨a⟩
      if own.isOne (widen 0.00001) then multiplied rest else multiplied (.matrix own.rows 3 none true :: rest)
  | s :: rest => s :: multiplied rest
  | [] => []
termination_by stages => stages.length

/-- `PreOptimize`, which goes on until nothing changes: each time something is removed. -/
def simplified (stages : List Stage) : List Stage := stages.length.fold (init := stages) fun _ _ stages => multiplied (withoutPairs stages)

/-! ## Something faster -/

/-- What Little CMS does with the bytes of a color. -/
inductive Way where
  /-- `FastIdentity16` -/
  | same
  /-- `FastEvaluateCurves8`: a table of 256 bytes for each color. -/
  | curves (tables : Array ByteArray)
  /-- `MatShaperEval16`: a table of 256 numbers for each color, a matrix, and a table of 16,385 bytes that is the same for every color. All numbers are 16,384ths. -/
  | shaper (first : Array (Array Int32)) (rows : Array (Array Int32)) (offsets : Array Int32)
  /-- `PrelinEval8`: a place on the axis of a grid for each byte of each color. -/
  | lines (places : Array (Array (Nat × Nat))) (grid : Grid UInt16)
deriving Inhabited

/-- How many numbers the tables have that curves are put into: `PRELINEARIZATION_POINTS`. -/
def points : Nat := 4096

/-- What comes out where all three colors are the same, as three tables. -/
def along (stages : List Stage) : Array Curve :=
  let all := (Array.range points).map fun i => let v := narrow (i.toFloat / (points - 1).toFloat); run stages #[v, v, v]
  (Array.range 3).map fun c => ⟨#[], all.map fun v => word (widen (v.getD c 0))⟩

/-- `OptimizeByJoiningCurves` -/
def joined (stages : List Stage) : Way :=
  let own := along stages
  if own.all (·.isLine) then .same else .curves (own.map fun c => ⟨(Array.range 256).map fun i => toByte (c.evalWord (ofByte i.toUInt8))⟩)

/-- `DOUBLE_TO_1FIXED14`, where a number that is too large becomes the least one. -/
def fixed14 (x : Float) : Int32 := let x := (x.fma 16384 0.5).floor; if 2147483648 ≤ x then .minValue else x.toInt32

/-- `SetMatShaper`. The number that is added is 16,384 times smaller than it should be, here as there. -/
def shaped (first : Array Curve) (rows : Array (Array Float)) (offsets? : Option (Array Float)) : Way :=
  .shaper (first.map fun c => (Array.range 256).map fun i => let y := c.eval (narrow (i.toFloat / 255)); if widen y < 131072 then fixed14 (widen y) else .maxValue)
    (rows.map (·.map fixed14)) (match offsets? with | some offsets => offsets.map fixed14 | none => #[0, 0, 0])

/-- `FillSecondShaper` for the curve of sRGB, which is the last stage of every way. -/
def lastShaper : Thunk ByteArray := Thunk.mk fun _ =>
  let c := Curve.ofFormula (-4) srgbNumbers
  ⟨(Array.range 16385).map fun i => let y := c.eval (narrow (i.toFloat / 16384)); toByte (word (widen (if y < 0 then 0 else if 1 < y then 1 else y)))⟩

/-- `cmsStageSampleCLut16bit` with `XFormSampler16`: a grid of what stages make of colors. -/
def gridOf (stages : List Stage) : Grid UInt16 :=
  let axis := (Array.range 33).map fun i => narrow ((placed i 33).toNat.toFloat / 65535)
  let values := axis.foldl (init := Array.mkEmpty (33 * 33 * 33 * 3)) fun out r => axis.foldl (init := out) fun out g => axis.foldl (init := out) fun out b =>
    (run stages #[r, g, b]).foldl (fun out x => out.push (word (widen x))) out
  { places := [33, 33, 33], outputs := 3, values }

/-- Where each byte is on an axis of the grid, behind a curve. -/
def linesOf (curves : Array Curve) : Array (Array (Nat × Nat)) := curves.map fun c => (Array.range 256).map fun i => placeOf 32 (c.evalWord (ofByte i.toUInt8))

/-- `PrelinEval8`, and `TetrahedralInterp16` for a grid without curves, which comes to the same. -/
def lookUp (places : Array (Array (Nat × Nat))) (grid : Grid UInt16) (r g b : UInt8) : Array UInt16 :=
  let at_ (c : Nat) (x : UInt8) : Nat × Nat := (places.getD c #[]).getD x.toNat (0, 0)
  let ((i, ri), (j, rj), (k, rk)) := (at_ 0 r, at_ 1 g, at_ 2 b)
  tetrahedral grid (i, j, k) (ri, rj, rk)

/-- `FixWhiteMisalignment`: if white doesn't become white, the corner of the grid where it is gets white, unless what it becomes is next to black. `At` is white behind the curves. -/
def whitened (places : Array (Array (Nat × Nat))) (at_ : Array UInt16) (grid : Grid UInt16) : Grid UInt16 :=
  let found := (lookUp places grid 255 255 255).toList
  let rec isRight : List UInt16 → Bool
    | [] => true
    | x :: rest => if 0xf000 < 0xffff - x.toNat then true else if x ≠ 0xffff then false else isRight rest
  let corner := at_.toList.map fun x => (x.toNat * 32 / 65535, x.toNat * 32 % 65535)
  match isRight found, corner with
  | false, [(i, 0), (j, 0), (k, 0)] =>
    let start := ((i * 33 + j) * 33 + k) * 3
    { grid with values := (List.range 3).foldl (fun values c => values.setIfInBounds (start + c) 0xffff) grid.values }
  | _, _ => grid

/-- `OptimizeByComputingLinearization`: a grid that is finer where colors change faster, if gray goes up or down all the way and isn't flat; and else `OptimizeByResampling`, a grid by itself. -/
def sampled (stages : List Stage) : Way :=
  let curves := (along stages).map (·.limited)
  if curves.all fun c => c.isMonotonic && !c.isFlat then
    let places := linesOf curves
    let grid := gridOf (.curves (curves.map (·.turned points)) :: stages)
    .lines places (whitened places (curves.map (·.evalWord 0xffff)) grid)
  else
    let places := linesOf (Array.replicate 3 (.sampled 2 fun i => if i = 0 then 0 else 0xffff))
    .lines places (whitened places #[0xffff, 0xffff, 0xffff] (gridOf stages))

/-- `_cmsOptimizePipeline` -/
def faster (stages : List Stage) : Way :=
  let stages := simplified stages
  if stages.all fun | .curves _ => true | _ => false then joined stages
  else match stages with
    | [.curves a, .matrix m 3 x _, .curves b] =>
      if m.size ≠ 3 then sampled stages
      else if x.isNone && (Matrix.mk m).isOne (1 / 65535) then joined [.curves a, .curves b]
      else shaped a m x
    | [.curves a, .matrix m 3 none _, .matrix n 3 x _, .curves b] =>
      if m.size ≠ 3 || n.size ≠ 3 then sampled stages else
        let own := (Matrix.mk n).times ⟨m⟩
        if x.isNone && own.isOne (1 / 65535) then joined [.curves a, .curves b] else shaped a own.rows x
    | _ => sampled stages

/-- A color: `cmsDoTransform`. -/
def Way.apply (w : Way) (r g b : UInt8) : UInt8 × UInt8 × UInt8 :=
  match w with
  | .same => (r, g, b)
  | .curves tables => let at_ (c : Nat) (x : UInt8) : UInt8 := (tables.getD c .empty)[x.toNat]?.getD 0; (at_ 0 r, at_ 1 g, at_ 2 b)
  | .shaper first rows offsets =>
    let at_ (c : Nat) (x : UInt8) : Int32 := (first.getD c #[]).getD x.toNat 0
    let (x, y, z) := (at_ 0 r, at_ 1 g, at_ 2 b)
    let last := lastShaper.get
    let out (c : Nat) : UInt8 :=
      let row := rows.getD c #[]
      let sum := (row.getD 0 0 * x + row.getD 1 0 * y + row.getD 2 0 * z + offsets.getD c 0 + 0x2000) >>> 14
      last[if sum < 0 then 0 else if 16384 < sum then 16384 else sum.toInt.toNat]?.getD 0
    (out 0, out 1, out 2)
  | .lines places grid => let v := lookUp places grid r g b; (toByte (v.getD 0 0), toByte (v.getD 1 0), toByte (v.getD 2 0))

/-- What WebKit does with the colors of a picture that has this profile; none if it leaves them as they are. -/
def way? (data : ByteArray) : Option Way := do return faster (← stages? (← Profile.read? data))

end Raster.Lcms
