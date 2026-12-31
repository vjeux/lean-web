import JpegXl.Jpeg
import JpegXl.Show

/-!
# JPEG XL decoded, for a look at it
-/

namespace JpegXl.Run

/-- A sample in 32 bits of IEEE 754, the lowest byte first. -/
def add (out : ByteArray) (v : Float) : ByteArray :=
  let n := v.toFloat32.toBits
  (((out.push n.toUInt8).push (n >>> 8).toUInt8).push (n >>> 16).toUInt8).push (n >>> 24).toUInt8

/-- The samples of a frame, one channel after the other. -/
def bytesOf (own : Array Plane) : ByteArray := own.foldl (init := .empty) fun out p => p.samples.foldl add out

end JpegXl.Run

open JpegXl in
def main (arguments : List String) : IO Unit := match arguments with
  | [file, out] => do
    let data ← IO.FS.readBinFile file
    match File.read data with
    | .error e => IO.println s!"file: {repr e}"
    | .ok own =>
      match own.decoded with
      | .error e => IO.println s!"{repr e}"
      | .ok (d, keeps) =>
        let (width, height) := d.image.turn.size d.image.size.width d.image.size.height
        IO.println s!"{width} {height} {3 + d.image.extra.size} {d.frames.size} level {own.level} xyb {d.image.isXyb} gray {d.image.colors.isGray} icc {(d.icc?.map (·.size)).getD 0} transfer {repr d.image.colors.gamma?} {d.image.colors.transfer} primaries {d.image.colors.primaries} extra {(repr (d.image.extra.map (·.kind))).pretty 1000} keeps its level {keeps}"
        for i in [0:d.frames.size] do IO.FS.writeBinFile s!"{out}.{i}" (Run.bytesOf (d.turned.getD i #[]))
  | ["show", file, out] => do
    match File.read (← IO.FS.readBinFile file) >>= File.seen with
    | .error e => IO.println s!"{repr e}"
    | .ok (all, keeps) =>
      IO.println s!"{all.size} frames, keeps its level {keeps}"
      for i in [0:all.size] do
        let one := all.getD i default
        IO.println s!"{i}: {repr one.seconds?} {one.code?} transparency {one.alpha?.isSome} {one.isAssociated}"
        IO.FS.writeBinFile s!"{out}.{i}" (Run.bytesOf (one.colors ++ one.alpha?.toArray))
  | ["alternate", file, out] => do
    let data ← IO.FS.readBinFile file
    match File.read data >>= fun own => own.alternate with
    | .error e => IO.println s!"{repr e}"
    | .ok (d, colors) => IO.println s!"transfer {colors.transfer} primaries {colors.primaries}"; for i in [0:d.frames.size] do IO.FS.writeBinFile s!"{out}.{i}" (Run.bytesOf (d.turned.getD i #[]))
  | ["jpeg", file, out] => do
    let data ← IO.FS.readBinFile file
    match File.read data >>= fun own => Jpeg.of own with
    | .error e => IO.println s!"{repr e}"
    | .ok none => IO.println "none"
    | .ok (some b) => IO.FS.writeBinFile out b; IO.println s!"{b.size} bytes"
  | _ => IO.println "lean-web-jxl [show|jpeg|alternate] <file> <out>"
