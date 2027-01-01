import Raster.Color.Icc.Profile
import Raster.Color.Qcms.Curve

/-!
# Which ICC profiles qcms reads, and as what

This follows `iccread.rs` and `matrix.rs`, and of `transform.rs` what makes a matrix of primaries, in the source of Firefox 162.0.2. qcms looks for the tables of the perceptual intent only, `A2B0` and `B2A0`. A tag is read from where it begins: its size in the
table of tags counts for nothing, but every byte has to be in the profile, and if one isn't, the profile is refused as a whole.

Converted from qcms in Firefox 162.0.2, from these files:

* <https://github.com/mozilla-firefox/firefox/blob/FIREFOX_162_0_2_RELEASE/gfx/qcms/src/iccread.rs>
* <https://github.com/mozilla-firefox/firefox/blob/FIREFOX_162_0_2_RELEASE/gfx/qcms/src/matrix.rs>
* <https://github.com/mozilla-firefox/firefox/blob/FIREFOX_162_0_2_RELEASE/gfx/qcms/src/transform.rs>
-/

namespace Raster.Qcms

open Raster.Icc (code)

/-- `Matrix`: three rows of three numbers. -/
structure Matrix where
  rows : Array (Array Float32) := #[#[0, 0, 0], #[0, 0, 0], #[0, 0, 0]]
deriving Inhabited

namespace Matrix

def at_ (m : Matrix) (r c : Nat) : Float32 := (m.rows.getD r #[]).getD c 0
def of (f : (r c : Nat) → Float32) : Matrix := ⟨(Array.range 3).map fun r => (Array.range 3).map (f r)⟩

/-- `Matrix::invert`, in binary32 but for its last step. -/
def inverse? (m : Matrix) : Option Matrix :=
  let a := m.at_
  let det := a 0 0 * a 1 1 * a 2 2 + a 0 1 * a 1 2 * a 2 0 + a 0 2 * a 1 0 * a 2 1 - a 0 0 * a 1 2 * a 2 1 - a 0 1 * a 1 0 * a 2 2 - a 0 2 * a 1 1 * a 2 0
  if det == 0 then none else
    let over := widen (1 / det)
    let high : Nat → Nat := fun | 2 => 1 | _ => 2
    let low : Nat → Nat := fun | 0 => 1 | _ => 0
    some (.of fun j i =>
      let p := widen (a (high i) (high j) * a (low i) (low j) - a (high i) (low j) * a (low i) (high j))
      narrow (over * if (i + j) % 2 = 1 then -p else p))

/-- `Matrix::multiply` -/
def times (a b : Matrix) : Matrix := .of fun r c => narrow (widen (a.at_ r 0 * b.at_ 0 c) + widen (a.at_ r 1 * b.at_ 1 c) + widen (a.at_ r 2 * b.at_ 2 c))

/-- `Matrix::eval` -/
def eval (m : Matrix) (v : Array Float32) : Array Float32 := (Array.range 3).map fun r => m.at_ r 0 * v.getD 0 0 + m.at_ r 1 * v.getD 1 0 + m.at_ r 2 * v.getD 2 0

end Matrix

/-- `s15Fixed16Number_to_float` -/
def ofFixed (n : Nat) : Float32 := n.toUInt32.toInt32.toFloat32 / 65536

/-- `set_rgb_colorants`: from linear colors to X, Y and Z under D50, as a profile says it, in 65,536ths. The x and y are those of red, green, blue and white. -/
def colorants? (xy : Array Float) : Option Matrix := do
  let at_ (i : Nat) : Float := xy.getD i 0
  let (xn, yn) := (at_ 6, at_ 7)
  guard (yn != 0)
  let z (i : Nat) : Float := 1 - at_ (2 * i) - at_ (2 * i + 1)
  let primaries : Matrix := ⟨#[#[narrow (at_ 0), narrow (at_ 2), narrow (at_ 4)], #[narrow (at_ 1), narrow (at_ 3), narrow (at_ 5)], #[narrow (z 0), narrow (z 1), narrow (z 2)]]⟩
  let scales := (← primaries.inverse?).eval #[narrow (xn / yn), 1, narrow ((1 - xn - yn) / yn)]
  let scale (i : Nat) : Float := widen (scales.getD i 0)
  let own : Matrix := ⟨#[(Array.range 3).map fun i => narrow (scale i * at_ (2 * i)), (Array.range 3).map fun i => narrow (scale i * at_ (2 * i + 1)), (Array.range 3).map fun i => narrow (scale i * z i)]⟩
  let cones : Matrix := ⟨#[#[0.8951, 0.2664, -0.1614], #[-0.7502, 1.7135, 0.0367], #[0.0389, -0.0685, 1.0296]]⟩
  let source := cones.eval #[narrow (xn / yn), 1, narrow ((1 - xn - yn) / yn)]
  let target := cones.eval #[0.9642, 1, 0.8249]
  let cone : Matrix := .of fun r c => if r = c then target.getD r 0 / source.getD r 0 else 0
  let m := ((← cones.inverse?).times (cone.times cones)).times own
  return .of fun r c =>
    let v := widen (m.at_ r c) * 65536
    v.toInt32.toFloat32 / 65536

/-- `lutType` -/
structure OlderTables where
  inputs : Nat
  grid : Nat
  matrix : Matrix
  first : Array (Array Float32)
  values : Array Float32
  last : Array (Array Float32)
deriving Inhabited

/-- `lutmABType` -/
structure NewerTables where
  isReversed : Bool
  grid : List Nat := []
  a : List Curve := []
  values : Option (Array Float32) := none
  m : List Curve := []
  matrix : Matrix := {}
  more : List Float32 := [0, 0, 0]
  b : List Curve := []
deriving Inhabited

/-- `Profile` -/
structure Profile where
  /-- Whether it is for red, green and blue, for gray or for four inks. -/
  space : Nat := code "RGB "
  isLab : Bool := false
  colorants : Matrix := {}
  curves? : Option (Curve × Curve × Curve) := none
  gray? : Option Curve := none
  older? : Option OlderTables := none
  newer? : Option NewerTables := none
  olderBack? : Option OlderTables := none
  newerBack? : Option NewerTables := none
deriving Inhabited

namespace Read

/-- A number of some bytes, if they are all there. -/
def number? (data : ByteArray) (i count : Nat) : Option Nat := if i + count ≤ data.size then some (bigEndian data i count) else none

/-- `read_curveType` with how many bytes it has. -/
def curve? (data : ByteArray) (i : Nat) : Option (Curve × Nat) := do
  let type ← number? data i 4
  if type = code "curv" then
    let count ← number? data (i + 8) 4
    guard (count ≤ 40000 && i + 12 + 2 * count ≤ data.size)
    return (.table ((Array.range count).map fun k => (bigEndian data (i + 12 + 2 * k) 2).toUInt16), 12 + 2 * count)
  guard (type = code "para")
  let count ← [1, 3, 4, 5, 7][← number? data (i + 8) 2]?
  guard (i + 12 + 4 * count ≤ data.size)
  let numbers := (List.range count).map fun k => ofFixed (bigEndian data (i + 12 + 4 * k) 4)
  guard !((count = 3 || count = 4) && numbers.getD 1 0 == 0)
  return (.formula numbers, 12 + 4 * count)

/-- `read_nested_curveType`, each one from a multiple of 4 on. -/
def curves? (data : ByteArray) (i : Nat) : (count : Nat) → Option (List Curve)
  | 0 => some []
  | count + 1 => do
    let (own, size) ← curve? data i
    return own :: (← curves? data (i + Icc.aligned size) count)

def matrixAt (data : ByteArray) (i : Nat) : Matrix := .of fun r c => ofFixed (bigEndian data (i + 12 * r + 4 * c) 4)

/-- `read_tag_lutType`; none for a profile that is refused. -/
def older? (data : ByteArray) (i : Nat) : Option OlderTables := do
  let isWide := (← number? data i 4) = code "mft2"
  let (before, behind) ← if isWide then some (← number? data (i + 48) 2, ← number? data (i + 50) 2) else some (256, 256)
  guard (2 ≤ before && before ≤ 4096 && 2 ≤ behind && behind ≤ 4096)
  let (ins, outs, grid) := (← number? data (i + 8) 1, ← number? data (i + 9) 1, ← number? data (i + 10) 1)
  guard ((ins = 3 || ins = 4) && outs = 3 && 0 < grid && grid ^ ins ≤ 500000)
  let (start, width) := (if isWide then i + 52 else i + 48, if isWide then 2 else 1)
  let middle := start + width * before * ins
  let last := middle + width * grid ^ ins * 3
  guard (last + width * behind * 3 ≤ data.size)
  let values (start count : Nat) : Array Float32 := (Array.range count).map fun k => if isWide then (bigEndian data (start + 2 * k) 2).toFloat32 / 65535 else (bigEndian data (start + k) 1).toFloat32 / 255
  return { inputs := ins, grid, matrix := matrixAt data (i + 12), first := (Array.range ins).map fun k => values (start + width * before * k) before, values := values middle (grid ^ ins * 3), last := (Array.range 3).map fun k => values (last + width * behind * k) behind }

/-- `read_tag_lutmABType`: nothing where tables have no form that qcms can use, which is no error, and none for a profile that is refused. -/
def newer? (data : ByteArray) (i : Nat) : Option (Option NewerTables) := do
  let type ← number? data i 4
  let (ins, outs) := (← number? data (i + 8) 1, ← number? data (i + 9) 1)
  if ins ≠ 3 || outs ≠ 3 then return none
  let place? (k : Nat) : Option Nat := do let own ← number? data (i + 12 + 4 * k) 4; return if own = 0 then 0 else i + own
  let (b, matrix, m, table, a) := (← place? 0, ← place? 1, ← place? 2, ← place? 3, ← place? 4)
  let grid ← if table = 0 then some [] else (List.range 3).mapM fun k => number? data (table + k) 1
  guard (!grid.contains 0)
  let count := if table = 0 then 0 else grid.foldl (· * ·) 1 * 3
  if 500000 < count then return none
  guard (matrix = 0 || matrix + 48 ≤ data.size)
  let a ← if a = 0 then some [] else curves? data a 3
  let m ← if m = 0 then some [] else curves? data m 3
  guard (b ≠ 0)
  let b ← curves? data b 3
  let values ← if table = 0 then some none else do
    let width ← number? data (table + 16) 1
    guard ((width = 1 || width = 2) && table + 20 + width * count ≤ data.size)
    some (some ((Array.range count).map fun k => if width = 2 then (bigEndian data (table + 20 + 2 * k) 2).toFloat32 / 65535 else (bigEndian data (table + 20 + k) 1).toFloat32 / 255))
  return some { isReversed := type = code "mBA ", grid, a, values, m, matrix := if matrix = 0 then {} else matrixAt data matrix, more := if matrix = 0 then [0, 0, 0] else (List.range 3).map fun k => ofFixed (bigEndian data (matrix + 36 + 4 * k) 4), b }

end Read

/-- `Profile::new_from_slice` -/
def Profile.read? (data : ByteArray) : Option Profile := do
  let size ← Read.number? data 0 4
  guard (size ≤ data.size && 64 < size && size < 4194304)
  let data := data.extract 0 size
  let number? := Read.number? data
  guard ((← number? 10 2) = 0)
  guard ([code "mntr", code "scnr", code "prtr", code "spac"].contains (← number? 12 4) && (← number? 64 4) ≤ 3)
  let space ← number? 16 4
  guard ([code "RGB ", code "GRAY", code "CMYK"].contains space)
  let connection ← number? 20 4
  guard (connection = code "XYZ " || connection = code "Lab ")
  let count ← number? 128 4
  guard (0 < count && count ≤ 1024 && 132 + 12 * count ≤ size)
  let row (k i : Nat) : Nat := bigEndian data (132 + 12 * k + 4 * i) 4
  guard ((List.range count).all fun k => row k 1 ≤ size)
  let tag? (name : String) : Option Nat := ((List.range count).find? fun k => row k 0 = code name).map fun k => row k 1
  let curve? (name : String) : Option Curve := do return (← Read.curve? data (← tag? name)).1
  let point? (name : String) : Option (Nat × Nat × Nat) := do
    let i ← tag? name
    guard ((← number? i 4) = code "XYZ ")
    return (← number? (i + 8) 4, ← number? (i + 12) 4, ← number? (i + 16) 4)
  -- The matrix beside the white of a device is read for its errors only.
  let _ ← match tag? "chad" with
    | none => some ()
    | some i => if number? i 4 = some (code "sf32") && i + 44 ≤ size then some () else none
  let own : Profile := { space, isLab := connection = code "Lab " }
  let isOlder (type : Nat) : Bool := type = code "mft1" || type = code "mft2"
  if space = code "GRAY" then return { own with gray? := some (← curve? "kTRC") }
  let tables? (name newer : String) : Option (Option OlderTables × Option NewerTables) := match tag? name with
    | none => some (none, none)
    | some i => do
      let type ← number? i 4
      if isOlder type then return (some (← Read.older? data i), none)
      if type = code newer then return (none, ← Read.newer? data i)
      return (none, none)
  if space = code "CMYK" then
    let (older?, newer?) ← tables? "A2B0" "mBA "
    return { own with older?, newer? }
  let (older?, newer?) ← tables? "A2B0" "mAB "
  let (olderBack?, newerBack?) ← tables? "B2A0" "mBA "
  let colorants ← if (tag? "rXYZ").isNone then some {} else do
    let (r, g, b) := (← point? "rXYZ", ← point? "gXYZ", ← point? "bXYZ")
    let row (f : Nat × Nat × Nat → Nat) : Array Float32 := #[ofFixed (f r), ofFixed (f g), ofFixed (f b)]
    some ⟨#[row (·.1), row (·.2.1), row (·.2.2)]⟩
  let curves? ← if (tag? "rTRC").isNone then some none else some (some (← curve? "rTRC", ← curve? "gTRC", ← curve? "bTRC"))
  return { own with older?, newer?, olderBack?, newerBack?, colorants, curves? }

/-- One with the same curve three times, by the x and y of red, green, blue and white. -/
def Profile.ofPoints? (xy : Array Float) (curve : Curve) : Option Profile := do return { colorants := ← colorants? xy, curves? := some (curve, curve, curve) }

/-- The x and y of red, green and blue for sRGB with its white, which comes from a temperature of 6,504 K (`white_point_from_temp`). -/
def srgbPoints : Array Float :=
  let t : Float := 6504
  let x := -4.6070 * (1e9 / (t * t * t)) + 2.9678 * (1e6 / (t * t)) + 0.09911 * (1e3 / t) + 0.244063
  #[0.64, 0.33, 0.3, 0.6, 0.15, 0.06, x, -3.0 * (x * x) + 2.87 * x - 0.275]

/-- `Profile::new_sRGB`, which Firefox's colors go to where no screen says otherwise. -/
def Profile.srgb : Thunk Profile := Thunk.mk fun _ => ((Profile.ofPoints? srgbPoints Curve.srgb.get).getD default)

/-- The primaries of H.273 and their white. -/
def pointsOf? (number : Nat) : Option (Array Float) := match number with
  | 1 => some #[0.640, 0.330, 0.300, 0.600, 0.150, 0.060, 0.3127, 0.3290]
  | 4 => some #[0.67, 0.33, 0.21, 0.71, 0.14, 0.08, 0.310, 0.316]
  | 5 => some #[0.64, 0.33, 0.29, 0.60, 0.15, 0.06, 0.3127, 0.3290]
  | 6 | 7 => some #[0.630, 0.340, 0.310, 0.595, 0.155, 0.070, 0.3127, 0.3290]
  | 8 => some #[0.681, 0.319, 0.243, 0.692, 0.145, 0.049, 0.310, 0.316]
  | 9 => some #[0.708, 0.292, 0.170, 0.797, 0.131, 0.046, 0.3127, 0.3290]
  | 10 => some #[1, 0, 0, 1, 0, 0, 1 / 3, 1 / 3]
  | 11 => some #[0.680, 0.320, 0.265, 0.690, 0.150, 0.060, 0.314, 0.351]
  | 12 => some #[0.680, 0.320, 0.265, 0.690, 0.150, 0.060, 0.3127, 0.3290]
  | 22 => some #[0.630, 0.340, 0.295, 0.605, 0.155, 0.077, 0.3127, 0.3290]
  | _ => none

/-- `qcms_profile_create_cicp` -/
def Profile.ofCodes? (primaries transfer : Nat) : Option Profile := do Profile.ofPoints? (← pointsOf? primaries) (← Curve.ofCode? transfer)

end Raster.Qcms
