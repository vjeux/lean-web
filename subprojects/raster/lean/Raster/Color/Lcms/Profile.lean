import Raster.Color.Icc.Profile
import Raster.Color.Lcms.Stage

/-!
# Which ICC profiles Little CMS reads, and as what

This follows `cmsio0.c`, `cmsio1.c` and `cmstypes.c` of version 2.16, for profiles of devices with red, green and blue, which are the only ones that WebKit has it use. A tag is read from where it begins: its size in the table of tags only says whether it is there, and a number that is behind the end
of the profile makes the whole tag unreadable.

Converted from Little CMS 2.16, from these files:

* <https://github.com/mm2/Little-CMS/blob/lcms2.16/src/cmsio0.c>
* <https://github.com/mm2/Little-CMS/blob/lcms2.16/src/cmsio1.c>
* <https://github.com/mm2/Little-CMS/blob/lcms2.16/src/cmstypes.c>
-/

namespace Raster.Lcms

open Raster.Icc (code)

/-! ## Numbers -/

/-- A number of so many bytes, if they are there. -/
def number? (data : ByteArray) (i count : Nat) : Option Nat := if i + count ≤ data.size then some (bigEndian data i count) else none

/-- `_cmsRead15Fixed16Number` -/
def fixed? (data : ByteArray) (i : Nat) : Option Float := (number? data i 4).map fun n => n.toUInt32.toInt32.toInt.toFloat / 65536
where
  /-- exact, for 32 bits fit into the 53 of a binary64 number -/
  _root_.Int.toFloat (n : Int) : Float := Float.ofInt n

/-- `_cmsReadFloat32Number`: 0 and normal numbers up to 10²⁰. -/
def float? (data : ByteArray) (i : Nat) : Option Float32 := do
  let bits := (← number? data i 4).toUInt32
  let x := Float32.ofBits bits
  guard ((widen x).abs ≤ 1.0e20 && (x == 0 || (bits >>> 23) &&& 0xFF != 0))
  return x

/-- So many of something, one after the other. -/
def all? {α : Type} (count : Nat) (f : Nat → Option α) : Option (Array α) :=
  count.foldM (init := #[]) fun i _ out => (f i).map out.push

/-! ## Curves -/

/-- `Type_Curve_Read` and `Type_ParametricCurve_Read`, from behind the type on, and where the curve ends. -/
def curve? (data : ByteArray) (i : Nat) (isFormula : Bool) : Option (Curve × Nat) := do
  if isFormula then
    let type ← number? data i 2
    let count ← [1, 3, 4, 5, 7][type]?
    return (.ofFormula (type + 1) (← all? count fun k => fixed? data (i + 4 + 4 * k)), i + 4 + 4 * count)
  match ← number? data i 4 with
  | 0 => return (.ofFormula 1 #[1], i + 4)
  | 1 => return (.ofFormula 1 #[(← number? data (i + 4) 2).toFloat / 256], i + 6)
  | count =>
    guard (count ≤ 0x7FFF && i + 4 + 2 * count ≤ data.size)
    return (.sampled count fun k => (bigEndian data (i + 4 + 2 * k) 2).toUInt16, i + 4 + 2 * count)

/-- `ReadSetOfCurves`: curves that begin at multiples of 4 from the start of the profile on, where the first needn't. -/
def curves? (data : ByteArray) : (count i : Nat) → Option (Array Curve)
  | 0, _ => some #[]
  | count + 1, i => do
    let type ← number? data i 4
    guard (type = code "curv" || type = code "para")
    let (own, stop) ← curve? data (i + 8) (type = code "para")
    let next := Icc.aligned stop
    guard (next ≤ data.size)
    return #[own] ++ (← curves? data count next)

/-! ## Tables -/

/-- Words of a grid, of a byte or two each. -/
def grid? (data : ByteArray) (i : Nat) (places : List Nat) (outputs bytes : Nat) : Option Stage := do
  guard (places.all (2 ≤ ·))
  let count := places.foldl (· * ·) outputs
  guard (0 < count && i + count * bytes ≤ data.size)
  let values := (Array.range count).map fun k => if bytes = 1 then ofByte (data[i + k]?.getD 0) else (bigEndian data (i + 2 * k) 2).toUInt16
  return .words { places, outputs, values } false

/-- Nine numbers as three rows. -/
def rowsOf (numbers : Array Float) : Array (Array Float) := (Array.range 3).map fun r => numbers.extract (3 * r) (3 * r + 3)

/-- `Type_LUT8_Read` and `Type_LUT16_Read` -/
def olderTables? (data : ByteArray) (i : Nat) (isWide : Bool) : Option (List Stage) := do
  let (inputs, outputs, grid) := (← number? data (i + 8) 1, ← number? data (i + 9) 1, ← number? data (i + 10) 1)
  guard (0 < inputs && inputs ≤ 15 && 0 < outputs && outputs ≤ 15 && grid ≠ 1)
  let m := rowsOf (← all? 9 fun k => fixed? data (i + 12 + 4 * k))
  let matrix := if inputs = 3 && !(Matrix.mk m).isOne (1 / 65535) then [Stage.matrix m 3 none true] else []
  let first ← if isWide then number? data (i + 48) 2 else some 256
  let last ← if isWide then number? data (i + 50) 2 else some 256
  let start := if isWide then i + 52 else i + 48
  guard (first ≤ 0x7FFF && last ≤ 0x7FFF)
  let bytes := if isWide then 2 else 1
  let tables? (count entries i : Nat) : Option (List Stage) := do
    if entries = 0 then return []
    guard (2 ≤ entries && i + count * entries * bytes ≤ data.size)
    return [.curves <| (Array.range count).map fun c => .sampled entries fun k =>
      let at_ := i + (c * entries + k) * bytes
      if isWide then (bigEndian data at_ 2).toUInt16 else ofByte (data[at_]?.getD 0)]
  let a ← tables? inputs first start
  let start := start + inputs * first * bytes
  let between ← if grid = 0 then some [] else (grid? data start (List.replicate inputs grid) outputs bytes).map ([·])
  let start := if grid = 0 then start else start + grid ^ inputs * outputs * bytes
  return matrix ++ a ++ between ++ (← tables? outputs last start)

/-- `Type_LUTA2B_Read` -/
def newerTables? (data : ByteArray) (i : Nat) : Option (List Stage) := do
  let (inputs, outputs) := (← number? data (i + 8) 1, ← number? data (i + 9) 1)
  guard (0 < inputs && inputs ≤ 15 && 0 < outputs && outputs ≤ 15)
  -- Distances are added to 32-bit numbers, which go around.
  let part? (k : Nat) (f : Nat → Option Stage) : Option (List Stage) := do
    let distance ← number? data (i + 12 + 4 * k) 4
    if distance = 0 then some [] else (f ((i + distance) % 2 ^ 32)).map ([·])
  let _ ← number? data (i + 28) 4
  let a ← part? 4 fun i => (curves? data inputs i).map .curves
  let c ← part? 3 fun i => do
    let places ← all? 16 fun k => number? data (i + k) 1
    guard (places.all (· ≠ 1))
    let bytes ← number? data (i + 16) 1
    guard ((bytes = 1 || bytes = 2) && i + 20 ≤ data.size)
    grid? data (i + 20) (places.toList.take inputs) outputs bytes
  let m ← part? 2 fun i => (curves? data outputs i).map .curves
  let matrix ← part? 1 fun i => do
    let numbers ← all? 12 fun k => fixed? data (i + 4 * k)
    return .matrix (rowsOf numbers) 3 (some (numbers.extract 9 12)) true
  let b ← part? 0 fun i => (curves? data outputs i).map .curves
  return a ++ c ++ m ++ matrix ++ b

/-! ## Elements -/

/-- `ReadPositionTable`: where things begin, behind a list of places and sizes. -/
def places? (data : ByteArray) (base i count : Nat) : Option (Array Nat) := do
  guard (0 < count && i ≤ data.size && count ≤ (data.size - i) / 8)
  all? count fun k => (number? data (i + 8 * k) 4).map fun n => (n + base) % 2 ^ 32

/-- `ReadSegmentedCurve`: a sampled part begins with a number that isn't there, and that is the value of the part before at its end. -/
def segments? (data : ByteArray) (i : Nat) : Option Curve := do
  guard ((← number? data i 4) = code "curf")
  let count ← number? data (i + 8) 2
  guard (0 < count && i + 12 ≤ data.size)
  let breaks ← all? (count - 1) fun k => float? data (i + 12 + 4 * k)
  let bounds := #[-farthest] ++ breaks ++ #[farthest]
  let parts ← count.foldM (init := ((#[] : Array Segment), i + 12 + 4 * (count - 1))) fun k _ (out, i) => do
    let (low, high) := (bounds.getD k 0, bounds.getD (k + 1) 0)
    let type ← number? data i 4
    if type = code "parf" then
      let formula ← number? data (i + 8) 2
      let numbers ← all? (← [4, 5, 5][formula]?) fun k => (float? data (i + 12 + 4 * k)).map widen
      some (out.push { low, high, type := formula + 6, numbers }, i + 12 + 4 * numbers.size)
    else if type = code "samf" then
      let steps ← number? data (i + 8) 4
      guard (i + 12 + 4 * steps ≤ data.size)
      let points ← all? steps fun k => float? data (i + 12 + 4 * k)
      some (out.push { low, high, type := 0, points := #[0] ++ points }, i + 12 + 4 * steps)
    else none
  -- Each of the missing numbers is there when the next one is looked for.
  let own := parts.1.size.fold (init := parts.1) fun k _ own => own.modify k fun s =>
    if s.type = 0 then { s with points := s.points.setIfInBounds 0 (narrow (evalSegments own (widen s.low))) } else s
  return { Curve.ofSegments parts.1 with segments := own }

/-- `Type_MPE_Read` and `ReadMPEElem` -/
def elements? (data : ByteArray) (i : Nat) : Option (List Stage) := do
  let (inputs, outputs, count) := (← number? data (i + 8) 2, ← number? data (i + 10) 2, ← number? data (i + 12) 4)
  guard (0 < inputs && inputs ≤ 15 && 0 < outputs && outputs ≤ 15)
  let stages ← (← places? data i (i + 16) count).toList.mapM fun i => do
    let type ← number? data i 4
    guard (i + 8 ≤ data.size)
    if type = code "bACS" || type = code "eACS" then return none
    let (m, n) := (← number? data (i + 8) 2, ← number? data (i + 10) 2)
    if type = code "cvst" then
      guard (0 < m && m = n)
      return some (.curves (← (← places? data i (i + 12) m).mapM (segments? data)))
    guard (0 < m && m ≤ 15 && 0 < n && n ≤ 15)
    if type = code "matf" then
      let numbers ← all? (m * n + n) fun k => (float? data (i + 12 + 4 * k)).map widen
      return some (.matrix ((Array.range n).map fun r => numbers.extract (r * m) (r * m + m)) m (some (numbers.extract (m * n) (m * n + n))) true)
    guard (type = code "clut" && i + 28 ≤ data.size)
    let places := (List.range m).map fun k => (data[i + 12 + k]?.getD 0).toNat
    let size := places.foldl (· * ·) n
    guard (places.all (2 ≤ ·) && i + 28 + 4 * size ≤ data.size)
    return some (.floats { places, outputs := n, values := ← all? size fun k => float? data (i + 28 + 4 * k) })
  let stages := stages.filterMap id
  guard (Stage.fit stages)
  guard ((stages.head?.map (·.inputs)).getD inputs = inputs && (stages.getLast?.map (·.outputs)).getD outputs = outputs)
  return stages

/-! ## Profiles -/

structure Profile where
  data : ByteArray
  /-- `deviceClass`, `colorSpace` and `pcs` -/
  kind : Nat
  space : Nat
  connection : Nat
  tags : List (Nat × Nat × Nat)

namespace Profile

/-- `cmsOpenProfileFromMem` -/
def read? (data : ByteArray) : Option Profile := do
  let count ← number? data 128 4
  guard ((← number? data 36 4) = code "acsp" && count ≤ 100)
  let (version, minor) := ((data[8]?.getD 0).toNat, (data[9]?.getD 0).toNat)
  guard (version < 5 || version = 5 && minor = 0)
  let kind := bigEndian data 12 4
  guard (kind = 0 || ["scnr", "mntr", "prtr", "link", "abst", "spac", "nmcl"].any (code · = kind))
  let size := min (bigEndian data 0 4) data.size
  let rows ← all? count fun k => do return (← number? data (132 + 12 * k) 4, ← number? data (136 + 12 * k) 4, ← number? data (140 + 12 * k) 4)
  let tags := rows.toList.filter fun (_, offset, length) => offset ≠ 0 && length ≠ 0 && offset + length ≤ size
  guard (isSet (tags.map (·.1)))
  return { data, kind, space := bigEndian data 16 4, connection := bigEndian data 20 4, tags }
where
  isSet : List Nat → Bool
    | [] => true
    | a :: rest => !rest.contains a && isSet rest

def isLab (p : Profile) : Bool := p.connection = code "Lab "

/-- `cmsIsTag`, and where the tag is. -/
def place? (p : Profile) (name : String) : Option Nat := (p.tags.find? (·.1 = code name)).map (·.2.1)

/-- `cmsReadTag`: where a tag begins that is long enough, and its type. -/
def tag? (p : Profile) (name : String) : Option (Nat × Nat) := do
  let (_, i, size) ← p.tags.find? (·.1 = code name)
  guard (8 ≤ size && i + 8 ≤ p.data.size)
  return (i, bigEndian p.data i 4)

/-- A curve of a color, which a type of an old program of Monaco can stand for as well. -/
def curve? (p : Profile) (name : String) : Option Curve := do
  let (i, type) ← p.tag? name
  guard (type = code "curv" || type = code "para" || type = 0x9478ee00)
  return (← Lcms.curve? p.data (i + 8) (type = code "para")).1

/-- X, Y and Z, or the type that Corbis had for them. -/
def point? (p : Profile) (name : String) : Option (Array Float) := do
  let (i, type) ← p.tag? name
  guard (type = code "XYZ " || type = 0x17A505B8)
  all? 3 fun k => fixed? p.data (i + 8 + 4 * k)

/-- The stages of a tag with tables, and whether it is of the type whose Lab is that of version 2. -/
def tables? (p : Profile) (name : String) : Option (List Stage × Bool) := do
  let (i, type) ← p.tag? name
  if type = code "mft2" then return (← olderTables? p.data i true, true)
  else if type = code "mft1" then return (← olderTables? p.data i false, false)
  else if type = code "mAB " then return (← newerTables? p.data i, false)
  else none

/-- The stages of a tag with elements, `DToB0` or `DToB1`. -/
def elements? (p : Profile) (name : String) : Option (List Stage) := do
  let (i, type) ← p.tag? name
  guard (type = code "mpet")
  Lcms.elements? p.data i

/-- `_cmsStageAllocLabV2ToV4` -/
def newerLab : Stage := .matrix #[#[65535 / 65280, 0, 0], #[0, 65535 / 65280, 0], #[0, 0, 65535 / 65280]] 3 none false

/-- `_cmsStageNormalizeFromLabFloat` and `_cmsStageNormalizeFromXyzFloat`: what elements give as the other stages write it. -/
def ofElements (p : Profile) : List Stage :=
  if p.isLab then [.matrix #[#[1 / 100, 0, 0], #[0, 1 / 255, 0], #[0, 0, 1 / 255]] 3 (some #[0, 128 / 255, 128 / 255]) false]
  else if p.connection = code "XYZ " then [.matrix #[#[32768 / 65535, 0, 0], #[0, 32768 / 65535, 0], #[0, 0, 32768 / 65535]] 3 none false]
  else []

/-- `BuildRGBInputMatrixShaper` -/
def shaper? (p : Profile) : Option (List Stage) := do
  let (r, g, b) := (← p.point? "rXYZ", ← p.point? "gXYZ", ← p.point? "bXYZ")
  let rows := (Array.range 3).map fun i => #[r, g, b].map fun c => c.getD i 0 * (1 / most)
  let own := [.curves #[← p.curve? "rTRC", ← p.curve? "gTRC", ← p.curve? "bTRC"], .matrix rows 3 none true]
  return if p.isLab then own ++ [.xyzToLab] else own

/-- `_cmsReadInputLUT` and `_cmsReadDevicelinkLUT` for the relative colorimetric intent: from a device to X, Y and Z or Lab. -/
def input? (p : Profile) : Option (List Stage) := do
  let isLink := p.kind = code "link" || p.kind = code "abst"
  if (p.place? "D2B1").isSome then return (← p.elements? "D2B1") ++ p.ofElements
  if isLink && (p.place? "D2B0").isSome then return ← p.elements? "D2B0"
  let name := if (p.place? "A2B1").isSome then "A2B1" else "A2B0"
  if (p.place? name).isNone then if isLink then none else return ← p.shaper?
  let (own, isOlder) ← p.tables? name
  let own := if isLink && p.isLab then own.map fun | .words g _ => .words g true | s => s else own
  return if isOlder && p.isLab then own ++ [newerLab] else own

end Profile

end Raster.Lcms
