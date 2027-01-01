import Raster.Conversion
import Raster.Libm
import Raster.Real.Elementary
import Raster.Real.Format

/-!
# The curves of qcms

Firefox changes the colors of pictures with its own library, `gfx/qcms` in the source of Firefox 162.0.2, which computes with binary32 numbers, with binary64 ones here and there, and with tables of 16-bit numbers in both directions. This file follows
`transform_util.rs`, and the curves that `iccread.rs` makes by itself.

Powers of binary32 numbers are those of the C library of Linux (`Raster.Libm.pow`), and those of binary64 numbers are the nearest ones, which a C library gives but for its last bit.

Converted from qcms in Firefox 162.0.2, from these files:

* <https://github.com/mozilla-firefox/firefox/blob/FIREFOX_162_0_2_RELEASE/gfx/qcms/src/transform_util.rs>
* <https://github.com/mozilla-firefox/firefox/blob/FIREFOX_162_0_2_RELEASE/gfx/qcms/src/iccread.rs>
-/

namespace Raster.Qcms

/-- x to the power y in binary64, for x from 0 to 1, or more where the power isn't below 0. -/
def power (x y : Rat) : Float :=
  if x ≤ 0 then if y = 0 then 1 else 0 else if x = 1 || y = 0 then 1
  else match (Real.ofRat 90 x).pow 80 (Real.ofRat 90 y) with
    | some i => .ofBits (Real.binary64.bitsOf (Real.binary64.nearest i.low)).toUInt64
    | none => if (1 < x) = (0 < y) then .ofBits 0x7ff0000000000000 else 0

/-- e to the power x. -/
def exp (x : Rat) : Float := match (Real.ofRat 90 x).exp 80 with
  | some i => .ofBits (Real.binary64.bitsOf (Real.binary64.nearest i.low)).toUInt64
  | none => 0

/-- The number that a finite binary64 one is. -/
def ratOf (x : Float) : Rat := ((Real.binary64.ofBits x.toBits.toNat).map (·.toRat)).getD 0

/-- `clamp_float`: between 0 and 1, and 0 for what is no number. -/
@[inline] def clamp (x : Float32) : Float32 := if 1 < x then 1 else if 0 ≤ x then x else 0

/-- `curveType`: the numbers of `curveType`, none for a line and one for a power, or those of a formula. -/
inductive Curve where
  | table (values : Array UInt16)
  | formula (numbers : List Float32)
deriving Inhabited

/-- `u8Fixed8Number_to_float` -/
def ofFixed8 (n : UInt16) : Float32 := n.toFloat32 / 256

/-- `float_to_u8Fixed8Number`, and the curve that is this power -/
def Curve.ofGamma (gamma : Float32) : Curve := .table #[if 255 + 255 / 256 < gamma then 0xffff else if gamma < 0 then 0 else (gamma * 256 + 0.5).floor.toUInt16]

/-- `build_trc_table`: a function of numbers from 0 to 1 at so many places. -/
def Curve.sampled (count : Nat) (f : Nat → Float) : Curve := .table <| (Array.range count).map fun i =>
  let y := f i * 65535 + 0.5
  (if 65535 < y then 65535 else if y < 0 then 0 else y).floor.toUInt16

/-! ## Between the numbers of a table -/

/-- `lut_interp_linear` -/
def between (x : Float) (table : Array UInt16) : Float32 :=
  if table.isEmpty then narrow x else
    let x := x * (table.size - 1).toFloat
    let (upper, lower) := (x.ceil, x.floor)
    let at_ (i : Float) : Float := (table[min i.toUInt64.toNat (table.size - 1)]?.getD 0).toNat.toFloat
    narrow (at_ upper * (1 - (upper - x)) + at_ lower * (upper - x)) * (1 / 65535)

/-- `lut_interp_linear16` -/
def between16 (v : Nat) (table : Array UInt16) : Nat :=
  let value := v * (table.size - 1)
  let at_ (i : Nat) : Nat := (table[i]?.getD 0).toNat
  (at_ ((value + 65534) / 65535) * (value % 65535) + at_ (value / 65535) * (65535 - value % 65535)) / 65535

/-- `lut_interp_linear_precache_output` -/
def betweenSteps (v : Nat) (table : Array UInt16) : UInt8 :=
  let value := v * (table.size - 1)
  let at_ (i : Nat) : Nat := (table[i]?.getD 0).toNat
  ((at_ ((value + 8190) / 8191) * (value % 8191) + at_ (value / 8191) * (8191 - value % 8191) + 8191 * 65535 / 255 / 2) / (8191 * 65535 / 255)).toUInt8

/-- `lut_interp_linear_float`, whose products are computed once with binary64 numbers and once without. -/
def betweenFloats (x : Float32) (table : Array Float32) : Float32 :=
  let x := x * (table.size - 1).toFloat32
  let (upper, lower) := (x.ceil, x.floor)
  let at_ (i : Float32) : Float32 := table[i.toUInt32.toNat]?.getD 0
  narrow (widen (at_ upper) * (1 - widen (upper - x)) + widen (at_ lower * (upper - x)))

/-! ## The other way round -/

/-- `lut_inverse_interp16`: where a table has a number. -/
def find (table : Array UInt16) (value : Nat) : Nat :=
  let length := table.size
  let at_ (i : Nat) : Nat := (table[i]?.getD 0).toNat
  let zeros := ((List.range (length - 1)).find? fun i => at_ i ≠ 0).getD (length - 1)
  if zeros = 0 && value = 0 then 0 else
    let poles := ((List.range (length - 1)).find? fun i => at_ (length - 1 - i) ≠ 65535).getD (length - 1)
    if (1 < zeros || 1 < poles) && value = 0 then 0 else
      let l : Int := if 1 < zeros then (zeros - 1) * 65535 / (length - 1) - 1 else 1
      let r : Int := if 1 < poles then (length - 1 - poles) * 65535 / (length - 1) + 1 else 65536
      if r ≤ l then 0 else
        match search value 18 l r 0 with
        | .inl found => found
        | .inr x =>
          let place := (length - 1).toFloat * ((x - 1).toFloat / 65535)
          let (low, high) := (place.floor.toUInt32.toNat, place.ceil.toUInt32.toNat)
          if low = high then x else
            let (y0, y1) := ((at_ low).toFloat, (at_ high).toFloat)
            let x0 := 65535 * low.toFloat / (length - 1).toFloat
            let x1 := 65535 * high.toFloat / (length - 1).toFloat
            let a := (y1 - y0) / (x1 - x0)
            let b := y0 - a * x0
            if a.abs < 0.01 then x else
              let f := (value.toFloat - b) / a
              if f < 0 then 0 else if 65535 ≤ f then 65535 else (f + 0.5).floor.toUInt32.toNat
where
  search (value : Nat) : (fuel : Nat) → (l r : Int) → (last : Nat) → Nat ⊕ Nat
    | 0, _, _, last => .inr last
    | fuel + 1, l, r, last =>
      if r ≤ l then .inr last else
        let x := (l + r) / 2
        -- A place behind the last one is counted from the first one again.
        let place := ((x - 1) % 65536).toNat
        let found := between16 place table
        if found = value then .inl place
        else if value < found then search value fuel l (x - 1) x.toNat else search value fuel (x + 1) r x.toNat

/-- `invert_lut` -/
def turned (table : Array UInt16) (count : Nat) : Array UInt16 :=
  (Array.range count).map fun i => (find table (i.toFloat * 65535 / (count - 1).toFloat + 0.5).floor.toUInt16.toNat).toUInt16

/-! ## Formulas -/

/-- `Param`: c x + f below d, and (a x + b)^g + e from there on. -/
structure Formula where
  g : Float32
  a : Float32 := 1
  b : Float32 := 0
  c : Float32 := 0
  d : Float32 := 0
  e : Float32 := 0
  f : Float32 := 0
deriving Inhabited

namespace Formula

def of : List Float32 → Formula
  | [g] => { g, c := 1 }
  | [g, a, b] => { g, a, b, d := -b / a }
  | [g, a, b, e] => { g, a, b, d := -b / a, e, f := e }
  | [g, a, b, c, d] => { g, a, b, c, d }
  | [g, a, b, c, d, e, f] => { g, a, b, c, d, e, f }
  | _ => default

def eval (p : Formula) (x : Float32) : Float32 := if x < p.d then p.c * x + p.f else Libm.pow (p.a * x + p.b) p.g + p.e

/-- `Param::invert` -/
def inverse? (p : Formula) : Option Formula := do
  let d := Libm.pow (p.a * p.d + p.b) p.g + p.e
  guard !(0.1 < (d - (p.c * p.d + p.f)).abs)
  let k := Libm.pow p.a p.g
  let (c, f) := if d ≤ 0 then (1, 0) else (1 / p.c, -p.f / p.c)
  let own : Formula := { g := 1 / p.g, a := 1 / k, b := -p.e / k, c, d, e := -p.b / p.a, f }
  guard ([own.g, own.a, own.b, own.c, own.d, own.e, own.f].all (·.isFinite))
  return own

/-- `to_lut` -/
def sampled (p : Formula) (count : Nat) : Array UInt16 := (Array.range count).map fun i => (p.eval (i.toFloat32 / (count - 1).toFloat32) * 65535).toUInt16

end Formula

namespace Curve

/-- `build_input_gamma_table`: the light for each of 256 bytes. -/
def light : Curve → Array Float32
  | .formula numbers => let p := Formula.of numbers; (Array.range 256).map fun (i : Nat) => clamp (p.eval (i.toFloat32 / 255))
  | .table values => match values.size with
    | 0 => (Array.range 256).map fun (i : Nat) => narrow (i.toFloat / 255)
    | 1 => (Array.range 256).map fun (i : Nat) => narrow (power (mkRat i 255) (mkRat (values[0]?.getD 0).toNat 256))
    | _ => (Array.range 256).map fun (i : Nat) => between (i.toFloat / 255) values

/-- `compute_precache`: the byte for each of 8,192 steps of light. -/
def bytes : Curve → ByteArray
  | .formula numbers =>
    let p := Formula.of numbers
    let table := (Array.range 256).map fun (i : Nat) => (clamp (p.eval (i.toFloat32 / 255)) * 65535).toUInt16
    steps fun v => betweenSteps v (turned table 256)
  | .table values => match values.size with
    | 0 => steps fun v => (v / 32).toUInt8
    | 1 => let gamma := 1 / ofFixed8 (values[0]?.getD 0); steps fun v => (255 * Libm.pow (v.toFloat32 / 8191) gamma).toUInt8
    | _ => let back := turned values (max values.size 256); steps fun v => betweenSteps v back
where
  steps (f : Nat → UInt8) : ByteArray := ⟨(Array.range 8192).map f⟩

/-- `build_output_lut`: the same as a table, for the way through more steps. -/
def backwards? : Curve → Option (Array UInt16)
  | .formula numbers => (Formula.of numbers).inverse?.map (·.sampled 256)
  | .table values => match values.size with
    | 0 => some <| (Array.range 4096).map fun (i : Nat) => (i.toFloat * 65535 / 4095 + 0.5).floor.toUInt16
    | 1 =>
      let gamma := 1 / ofFixed8 (values[0]?.getD 0)
      some <| (Array.range 4096).map fun (i : Nat) => (if gamma.isInf then (if i = 4095 then 65535.5 else 0.5) else power (mkRat i 4095) (ratOf (widen gamma)) * 65535 + 0.5).floor.toUInt16
    | _ => some (turned values (max values.size 256))

/-- `build_sRGB_gamma_table` -/
def srgb : Thunk Curve := Thunk.mk fun _ => .sampled 1024 fun (i : Nat) =>
  let x := i.toFloat / 1023
  if 0.04045 ≤ x then power (ratOf (1 / 1.055 * x + 0.055 / 1.055)) (ratOf 2.4) else 1 / 12.92 * x

/-- `curveType::try_from` for a transfer function of H.273, of which some are missing. -/
def ofCode? (number : Nat) : Option Curve := match number with
  | 1 | 6 | 14 | 15 =>
    let a : Float32 := 1 / 1.099
    some (.formula [1 / 0.45, a, 1 - a, 1 / 4.5, 4.5 * 0.018])
  | 4 => some (.ofGamma 2.2)
  | 5 => some (.ofGamma 2.8)
  | 8 => some (.ofGamma 1)
  | 9 => some (.sampled 1024 fun (i : Nat) => power 10 (ratOf (2 * (i.toFloat / 1023) - 2)))
  | 10 => some (.sampled 1024 fun (i : Nat) => power 10 (ratOf (2.5 * (i.toFloat / 1023) - 2.5)))
  | 13 => some srgb.get
  | 16 => some (.sampled 1024 fun (i : Nat) =>
    let x := power (ratOf (i.toFloat / 1023)) (ratOf (1 / 78.84375))
    let over := x - 0.8359375
    power (ratOf ((if 0 < over then over else 0) / (18.8515625 - 18.6875 * x))) (ratOf (1 / 0.1593017578125)))
  | 18 => some (.sampled 1024 fun (i : Nat) =>
    let x := i.toFloat / 1023
    if x ≤ 0.5 then x * x / 3 else (exp (ratOf ((x - 0.55991073) / 0.17883277)) + 0.28466892) / 12)
  | _ => none

end Curve

end Raster.Qcms
