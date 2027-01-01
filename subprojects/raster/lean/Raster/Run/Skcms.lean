import Protocol.Json
import Raster.Color.Skcms.Fit
import Raster.Color.Skia.Space

/-!
# What the program says of an ICC profile as skcms has it (spec 065 FR7, FR14)

`{"skcms": "<path>"}` asks for everything that skcms's own tool prints of a profile, `dump_profile` in `test_only.c`, and gets `"read"`, and where this is true the numbers of all its lines: those of binary32 by their bits, in the order in which they are printed. Which
words stand around them is up to whoever asks. `"rust": true` asks for the profile as Chromium reads it.

Converted from skcms at the revision that Skia has at milestone 159, from this file:

* <https://skia.googlesource.com/skcms/+/28c6804147982fedb8e07c411531e7ef75cae864/test_only.c>
-/

namespace Raster.Run

open Protocol (Json)
open Raster.Icc (code)
open Raster.Skcms

private def bits (x : Float32) : Json := .num x.toBits.toNat
private def whole (n : Nat) : Json := .num n
private def optional {α : Type} (x? : Option α) (f : α → Json) : Json := (x?.map f).getD .null

/-- `dump_transfer_function`: the seven numbers, how far it is from its table, the step at `d` where there are two parts, what 1 becomes, and whether it is nearly that of sRGB or the one that changes nothing. -/
private def functionOf (t : Skcms.Transfer) (error? : Option Float32 := none) : Json :=
  let gap := (powAlone (t.a * t.d + t.b) t.g + t.e) - (t.c * t.d + t.f)
  let own := Skcms.Curve.function t
  .obj [("numbers", .arr ([t.g, t.a, t.b, t.c, t.d, t.e, t.f].map bits)), ("error", optional (error?.filter (0 < ·)) bits), ("gap", if 0 < t.d then bits gap else .null), ("one", bits (t.eval 1)),
    ("like", if own.isUndoneBy .toSrgb then .str "sRGB" else if own.isUndoneBy .linear then .str "Identity" else .null)]

/-- `dump_curve` -/
private def curveOf : Skcms.Curve → Json
  | .function t => functionOf t
  | .table values => .obj [("bits", whole (8 * values.width)), ("count", whole values.count), ("isSrgb", .bool ((Skcms.Curve.table values).isUndoneBy .toSrgb)),
    ("near", optional (Skcms.Curve.table values).near? fun (t, error) => functionOf t (some error))]

private def matrixOf (m : Skcms.Matrix) (isWide : Bool) : Json :=
  .arr ([m.x, m.y, m.z].flatMap fun r => ([r.a, r.b, r.c] ++ if isWide then [r.more] else []).map bits)

/-- The steps through tables, in the order from the device to the connection space. -/
private def tablesOf (t : Tables) : Json :=
  .obj [("device", .arr (t.device.map curveOf)), ("grid", .arr (t.grid.map whole)), ("bits", whole (8 * t.values.width)), ("middle", .arr (t.middle.map curveOf)), ("matrix", matrixOf t.matrix true), ("connected", .arr (t.connected.map curveOf))]

/-- `skcms_GetInputChannelCount`, −1 where the parts of a profile don't agree or its space isn't known. -/
private def inputsOf (p : Skcms.Profile) (hasGray : Bool) : Int :=
  let spaces : List (String × Nat) := [("CMYK", 4), ("GRAY", 1), ("RGB ", 3), ("Lab ", 3), ("XYZ ", 3), ("Luv ", 3), ("YCbr", 3), ("Yxy ", 3), ("HSV ", 3), ("HLS ", 3), ("CMY ", 3),
    ("2CLR", 2), ("3CLR", 3), ("4CLR", 4), ("5CLR", 5), ("6CLR", 6), ("7CLR", 7), ("8CLR", 8), ("9CLR", 9), ("ACLR", 10), ("BCLR", 11), ("CCLR", 12), ("DCLR", 13), ("ECLR", 14), ("FCLR", 15)]
  let ofTables? := p.forward?.map fun t => if t.grid.isEmpty then 3 else t.grid.length
  let ofCurves? := if hasGray then some 1 else p.curves?.map fun _ => 3
  match spaces.find? fun (name, _) => p.space = code name with
  | none => -1
  | some (_, n) => if ofTables?.any (· ≠ n) || ofCurves?.any (· ≠ n) then -1 else n

/-- What is said of a profile. -/
def skcmsAnswer (data : ByteArray) (isRust : Bool) : Json :=
  match Skcms.Profile.read? isRust data with
  | none => .obj [("read", .bool false)]
  | some p =>
    let header := Icc.Header.of data
    let row (k i : Nat) : Nat := bigEndian data (132 + 12 * k + 4 * i) 4
    let tags := (List.range (bigEndian data 128 4)).map fun k => (row k 0, bigEndian data (row k 1) 4, row k 2, row k 1)
    let tag? (name : String) : Option Nat := (tags.find? (·.1 = code name)).map fun (_, _, _, offset) => offset
    let size (name : String) : Nat := ((tags.find? (·.1 = code name)).map fun (_, _, size, _) => size).getD 0
    let isInk := Skcms.isInk p
    let bytes := Raster.Skia.ColorSpace.samples
    let count := if isInk then 4 else 3
    let at_ (i : Nat) : Float32 := ofByte (bytes[i]?.getD 0)
    let colors := (List.range (252 / count)).map fun i => (⟨at_ (count * i), at_ (count * i + 1), at_ (count * i + 2), if isInk then at_ (4 * i + 3) else 1⟩ : Skcms.Pixel)
    let light? := (Skcms.transform? p .xyz).map fun f => colors.map fun c => f (Skcms.inked isInk c)
    let back? := do
      let f ← Skcms.bytes? .xyz (← p.target) .straight .straight
      let all := (← light?).flatMap fun v => let c := f { v with a := 1 }; (([c.r, c.g, c.b] ++ if isInk then [c.a] else []).map fun x => (toByte x).toNat)
      some ((all.zip (bytes.toList.map (·.toNat))).map fun (a, b) => if a < b then b - a else a - b)
    let edges? := (Skcms.bytes? p .srgb .straight .straight).map fun f => (List.range 81).map fun i =>
      let of (k : Nat) : Float32 := ofByte (match i / k % 3 with | 0 => 0 | 1 => 127 | _ => 255)
      let c := f ⟨of 1, of 3, of 9, of 27⟩
      (toByte c.r).toNat + 256 * ((toByte c.g).toNat + 256 * ((toByte c.b).toNat + 256 * (toByte c.a).toNat))
    let best? := p.single?
    let errors (t : Skcms.Transfer) : Json := optional p.curves? fun (r, g, b) => .arr ([r, g, b].map fun c => bits (c.farthest t))
    let three (offset : Nat) (n : Nat) : Json := .arr ((List.range n).map fun k => bits (Skcms.fixed data (offset + 8 + 4 * k)))
    let typed (name type : String) (least : Nat) : Option Nat := (tag? name).filter fun offset => bigEndian data offset 4 = code type && least ≤ size name
    .obj [("read", .bool true), ("size", whole header.size), ("space", whole header.space), ("connection", whole header.connection), ("inputs", .num (inputsOf p (tag? "kTRC").isSome)),
      ("tags", .arr (tags.map fun (name, type, size, offset) => .arr ([name, type, size, offset].map whole))),
      ("curves", optional p.curves? fun (r, g, b) => .arr ([r, g, b].map curveOf)), ("areSrgb", .bool (p.curves?.any fun (r, g, b) => [r, g, b].all (·.isUndoneBy .toSrgb))),
      ("best", optional best? fun t => functionOf t), ("inverse", optional (best?.bind (·.invert?)) fun t => functionOf t), ("errors", optional (best?.bind (·.invert?)) errors),
      ("matrix", optional p.toXyz? fun m => matrixOf m false), ("forward", optional p.forward? tablesOf), ("backward", optional p.backward? tablesOf),
      ("chad", optional (typed "chad" "sf32" 44) (three · 9)), ("white", optional (typed "wtpt" "XYZ " 20) (three · 3)),
      ("codes", optional p.codePoints? fun (a, b, c, d) => .arr ([a, b, c, d].map whole)), ("gains", optional p.gains? fun own => .arr (own.toList.map fun b => whole b.toNat)),
      ("light", optional light? fun all => .arr (all.flatMap fun v => [v.r, v.g, v.b].map bits)), ("back", optional back? fun all => .arr (all.map whole)), ("edges", optional edges? fun all => .arr (all.map whole)),
      ("isSrgb", .bool (Raster.Skia.ColorSpace.areAlike p .srgb))]

end Raster.Run
