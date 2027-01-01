import Raster.Color.Icc.Curve
import Raster.Color.Skcms.Transfer

/-!
# Which ICC profiles skcms reads, and as what

Two readers are in use, which do nearly the same: `skcms_Parse` in `modules/skcms/skcms.cc`, and the one that Chromium 159.0.8154.112 is built with, `rust/icc/icc_parse.rs`. Both take the first tag of a name, and refuse a profile as a whole when a tag that
they look for is there and can't be read. They look for curves with a matrix, for the tables of the perceptual and the relative intent, in this order, and for the numbers of H.273. Nothing else counts: not the class of the profile, not the intent in its
header, no tag with `float32Number`s, and no white of a medium.

`Profile.read?` says where the two differ.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/modules/skcms/skcms.cc>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/rust/icc/icc_parse.rs>
-/

namespace Raster.Skcms

open Raster.Icc (code Header Numbers)

/-- `read_big_fixed` -/
def fixed (data : ByteArray) (i : Nat) : Float32 := (bigEndian data i 4).toUInt32.toInt32.toFloat32 * (1 / 65536)

/-- `skcms_Curve` -/
inductive Curve where
  | function (own : Transfer)
  | table (values : Numbers)
deriving Inhabited

/-- `skcms_A2B` and `skcms_B2A`, which have the same steps in opposite orders: curves on the side of the device with a table of several dimensions beside them, curves beside a matrix, and curves on the side of the connection space. The first two can be missing. -/
structure Tables where
  device : List Curve := []
  /-- How many numbers each channel that goes into the table has there. -/
  grid : List Nat := []
  values : Numbers := ⟨.empty, 0, 2, 0⟩
  middle : List Curve := []
  matrix : Matrix := .one
  connected : List Curve
deriving Inhabited

/-- `skcms_ICCProfile` -/
structure Profile where
  space : Nat := code "RGB "
  isLab : Bool := false
  curves? : Option (Curve × Curve × Curve) := none
  toXyz? : Option Matrix := none
  forward? : Option Tables := none
  backward? : Option Tables := none
  /-- Primaries, transfer function, matrix and whether all numbers are used. -/
  codePoints? : Option (Nat × Nat × Nat × Nat) := none
  /-- What `HAGC` says of bright lights, as SMPTE ST 2094-50 has it, unread. -/
  gains? : Option ByteArray := none
deriving Inhabited

/-- `skcms_sRGB_profile` and `skcms_XYZD50_profile` -/
def Profile.ofSpace (transfer : Transfer) (toXyz : Matrix) : Profile := { curves? := some (.function transfer, .function transfer, .function transfer), toXyz? := some toXyz }
def Profile.srgb : Profile := .ofSpace .srgb .srgb
def Profile.xyz : Profile := .ofSpace .linear .one

namespace Read

/-- The largest table of a curve, and of more channels. -/
def mostValues : Nat := 2 ^ 24
def mostPoints : Nat := 350000000

/-- `read_curve`: a curve from some place on, and how many bytes it has. -/
def curve? (tag : ByteArray) (i : Nat) : Option (Curve × Nat) := do
  guard (i + 12 ≤ tag.size)
  if bigEndian tag i 4 = code "curv" then
    let count := bigEndian tag (i + 8) 4
    guard (i + 12 + 2 * count ≤ tag.size && count ≤ mostValues)
    return (match count with
      | 0 => .function .linear
      | 1 => .function { g := (bigEndian tag (i + 12) 2).toFloat32 * (1 / 256) }
      | _ => .table { data := tag, start := i + 12, width := 2, count }, 12 + 2 * count)
  else
    guard (bigEndian tag i 4 = code "para")
    let kind := bigEndian tag (i + 8) 2
    let size ← [4, 12, 16, 20, 28][kind]?
    guard (i + 12 + size ≤ tag.size)
    let at_ (k : Nat) : Float32 := fixed tag (i + 12 + 4 * k)
    let own : Transfer := match kind with
      | 0 => { g := at_ 0 }
      | 1 => { g := at_ 0, a := at_ 1, b := at_ 2, d := -at_ 2 / at_ 1 }
      | 2 => { g := at_ 0, a := at_ 1, b := at_ 2, d := -at_ 2 / at_ 1, e := at_ 3, f := at_ 3 }
      | 3 => { g := at_ 0, a := at_ 1, b := at_ 2, c := at_ 3, d := at_ 4 }
      | _ => { g := at_ 0, a := at_ 1, b := at_ 2, c := at_ 3, d := at_ 4, e := at_ 5, f := at_ 6 }
    guard (!((kind = 1 || kind = 2) && own.a == 0) && own.kind = .srgbish)
    return (.function own, 12 + size)

/-- `read_curves`, each one from a multiple of 4 on, counted from the first. Chromium's reader wants the bytes up to the next multiple of 4 behind the last one too. -/
def curves? (isRust : Bool) (tag : ByteArray) (i : Nat) : (count : Nat) → Option (List Curve)
  | 0 => some []
  | count + 1 => do
    let (own, size) ← curve? tag i
    let next := i + Icc.aligned size
    guard (!isRust || next ≤ tag.size)
    return own :: (← curves? isRust tag next count)

/-- The three numbers of a tag of `XYZType`. -/
def point? (tag : ByteArray) : Option (Float32 × Float32 × Float32) := if 20 ≤ tag.size && bigEndian tag 0 4 = code "XYZ " then some (fixed tag 8, fixed tag 12, fixed tag 16) else none

/-- Whether tables with so many channels are read: three on the side of the connection space, and on the other one up to four when they go in and three or four when they come out. -/
def isFitting (isForward : Bool) (ins outs least : Nat) : Bool := if isForward then outs = 3 && least ≤ ins && ins ≤ 4 else ins = 3 && 3 ≤ outs && outs ≤ 4

/-- `read_tag_mft1` and `read_tag_mft2`. The matrix of these types is not looked at. -/
def older? (tag : ByteArray) (isForward : Bool) : Option Tables := do
  let isWide := bigEndian tag 0 4 = code "mft2"
  guard ((if isWide then 52 else 48) ≤ tag.size)
  let (ins, outs, grid) := (bigEndian tag 8 1, bigEndian tag 9 1, bigEndian tag 10 1)
  guard (isFitting isForward ins outs 1 && 2 ≤ grid && grid ^ ins ≤ mostPoints)
  let (before, behind) := if isWide then (bigEndian tag 48 2, bigEndian tag 50 2) else (256, 256)
  guard (2 ≤ before && before ≤ 4096 && 2 ≤ behind && behind ≤ 4096)
  let (start, width) := if isWide then (52, 2) else (48, 1)
  let middle := start + width * before * ins
  let last := middle + width * grid ^ ins * outs
  guard (last + width * behind * outs ≤ tag.size)
  let of (start entries count : Nat) : List Curve := (List.range count).map fun k => .table { data := tag, start := start + width * entries * k, width, count := entries }
  let (first, last) := (of start before ins, of last behind outs)
  let (device, connected) := if isForward then (first, last) else (last, first)
  return { device, connected, grid := List.replicate ins grid, values := { data := tag, start := middle, width, count := grid ^ ins * outs } }

/-- `read_tag_mab` and `read_tag_mba`. `behind` is how many bytes there are from the beginning of the tag to the end of all: skcms reads the last values of a table with more bytes than they have, and wants these to be there. -/
def newer? (isRust : Bool) (tag : ByteArray) (isXyz isForward : Bool) (behind : Nat) : Option Tables := do
  guard (32 ≤ tag.size)
  let (ins, outs) := (bigEndian tag 8 1, bigEndian tag 9 1)
  guard (isFitting isForward ins outs (if isRust then 1 else 0))
  let place (k : Nat) := bigEndian tag (12 + 4 * k) 4
  guard (place 0 ≠ 0)
  let connected ← curves? isRust tag (place 0) 3
  let (middle, matrix) ← if place 2 = 0 then if place 1 = 0 then some ([], .one) else none else do
    guard (place 1 ≠ 0)
    let middle ← curves? isRust tag (place 2) 3
    guard (place 1 + 48 ≤ tag.size)
    let factor : Float32 := if !isXyz then 1 else if isForward then 65535 / 32768 else 32768 / 65535
    let at_ (k : Nat) : Float32 := factor * fixed tag (place 1 + 4 * k)
    let row (k : Nat) : Row := { a := at_ (3 * k), b := at_ (3 * k + 1), c := at_ (3 * k + 2), more := at_ (9 + k) }
    some (middle, ⟨row 0, row 1, row 2⟩)
  let own : Tables := { connected, middle, matrix }
  if place 4 = 0 then
    guard (place 3 = 0 && ins = outs)
    return own
  guard (place 3 ≠ 0)
  let device ← curves? isRust tag (place 4) (if isForward then ins else outs)
  let start := place 3 + 20
  guard (start ≤ tag.size)
  let width := bigEndian tag (place 3 + 16) 1
  let grid := (List.range ins).map fun k => bigEndian tag (place 3 + k) 1
  let count := grid.foldl (· * ·) 1
  guard ((width = 1 || width = 2) && grid.all (2 ≤ ·) && count ≤ mostPoints && start + width * count * outs ≤ tag.size)
  guard (isRust || outs ≠ 3 || start + width * count * outs + width ≤ behind)
  return if ins = 0 then own else { own with device, grid, values := { data := tag, start, width, count := count * outs } }

end Read

/-- A profile, or none where it is refused: as `skcms_Parse` has it, or Chromium's reader for `isRust`. The second one wants the bytes up to a multiple of 4 behind the curves of `lutAToBType`, though no size counts them (ICC.1:2022, 7.3.5), and it doesn't look for
the three curves of a profile for gray that has not the one for it. The first one wants one or two bytes behind a table. -/
def Profile.read? (isRust : Bool) (data : ByteArray) : Option Profile := do
  guard (132 ≤ data.size)
  let header := Header.of data
  let count := bigEndian data 128 4
  guard (header.signature = code "acsp" && header.size ≤ data.size && 132 + 12 * count ≤ header.size && header.major ≤ 4)
  let (x, y, z) := (fixed data 68, fixed data 72, fixed data 76)
  guard !(0.0100 < (x - 0.9642).abs || 0.0100 < (y - 1.0000).abs || 0.0100 < (z - 0.8249).abs)
  let row (k i : Nat) : Nat := bigEndian data (132 + 12 * k + 4 * i) 4
  guard ((List.range count).all fun k => 4 ≤ row k 2 && row k 1 + row k 2 ≤ header.size)
  let isXyz := header.connection = code "XYZ "
  guard (isXyz || header.connection = code "Lab ")
  -- The bytes of the first tag of a name, and where they begin.
  let tag? (name : String) : Option (ByteArray × Nat) := ((List.range count).find? fun k => row k 0 = code name).map fun k => (data.extract (row k 1) (row k 1 + row k 2), row k 1)
  let whole? {α : Type} (name : String) (read : ByteArray → Option α) : Option (Option α) := match tag? name with | none => some none | some (tag, _) => (read tag).map some
  let curve? (tag : ByteArray) : Option Curve := (Read.curve? tag 0).map (·.1)
  let isGray := header.space = code "GRAY"
  let (curves?, toXyz?) ← if isGray && (isRust || (tag? "kTRC").isSome) then do
      let own := (← whole? "kTRC" curve?).map fun own => (own, own, own)
      some (own, if own.isSome && isXyz then some (Matrix.of x 0 0 0 y 0 0 0 z) else none)
    else do
      let all (names : List String) : Bool := names.all fun name => (tag? name).isSome
      let curves ← if all ["rTRC", "gTRC", "bTRC"] then do some (some (← (← whole? "rTRC" curve?), ← (← whole? "gTRC" curve?), ← (← whole? "bTRC" curve?))) else some none
      let toXyz ← if all ["rXYZ", "gXYZ", "bXYZ"] then do
          let (r, g, b) := (← (← whole? "rXYZ" Read.point?), ← (← whole? "gXYZ" Read.point?), ← (← whole? "bXYZ" Read.point?))
          some (some (Matrix.of r.1 g.1 b.1 r.2.1 g.2.1 b.2.1 r.2.2 g.2.2 b.2.2))
        else some none
      some (curves, toXyz)
  let tables? (isForward : Bool) : Option (Option Tables) :=
    match (tag? (if isForward then "A2B0" else "B2A0")).or (tag? (if isForward then "A2B1" else "B2A1")) with
    | none => some none
    | some (tag, start) =>
      let type := bigEndian tag 0 4
      if type = code "mft1" || type = code "mft2" then (Read.older? tag isForward).map some
      else if type = code (if isForward then "mAB " else "mBA ") then (Read.newer? isRust tag isXyz isForward (data.size - start)).map some
      else none
  let forward? ← tables? true
  let backward? ← tables? false
  let codePoints? ← whole? "cicp" fun tag => if 12 ≤ tag.size && bigEndian tag 0 4 = code "cicp" then some (bigEndian tag 8 1, bigEndian tag 9 1, bigEndian tag 10 1, bigEndian tag 11 1) else none
  let gains? ← whole? "HAGC" fun tag => if 12 ≤ tag.size && bigEndian tag 0 4 = code "hagc" && 12 + bigEndian tag 8 4 ≤ tag.size then some (tag.extract 12 (12 + bigEndian tag 8 4)) else none
  guard (forward?.isSome || curves?.isSome && toXyz?.isSome)
  return { space := header.space, isLab := !isXyz, curves?, toXyz?, forward?, backward?, codePoints?, gains? }

end Raster.Skcms
