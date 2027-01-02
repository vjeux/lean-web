/- Ported from libjpeg-turbo 3.2.2, and under its licenses, which are in `spec-data/libjpeg-turbo/3.2.2/LICENSE.md` with what is changed. This software is based in part on the work of the Independent JPEG Group. -/
import Images.Jpeg.Libjpeg.Samples

/-!
# How libjpeg-turbo makes pixels from components

T.81 says only how large each component is (§A.1.1), and T.871 where its samples stand (§6.2). libjpeg-turbo's way to more samples weighs the nearest ones by their distance, and has its own rounding for each side, so that
it does not lean to one. It does so for components of half the width, of half the height, or of both; for all others, and for those of two columns at most, every sample stands several times.

T.871 has the conversion to RGB with its rounding (§7). libjpeg-turbo has factors of 16 bits behind the point, rounds the parts of red and blue by themselves, and both parts of green together.
-/

namespace Images.Jpeg.Libjpeg

/-- What the components of a file are. -/
inductive Colors where
  | gray
  | rgb
  | ycc
  | cmyk
  | ycck
  /-- Another number of components. -/
  | unknown
deriving Repr, DecidableEq, Inhabited

/-- Samples beside each other: those of `band` from `start` on. -/
structure Line where
  band : Band
  start : Nat
deriving Inhabited

@[inline] def Line.at_ (l : Line) (x : Nat) : UInt32 := l.band[l.start + x]!

@[inline] def Line.make (width : Nat) (sample : Nat → UInt32) : Line := ⟨Nat.fold width (init := .emptyWithCapacity width) fun x _ out => out.push (sample x), 0⟩

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmainct.c#L216-L250
/-- Which line the neighbor of line `y` is, by which half of a line of the component it is: the one above or the one below. The first line and the last one are their own neighbors. -/
def neighbor (count y : Nat) : Nat := if y % 2 = 0 then y / 2 - 1 else min (y / 2 + 1) (count - 1)

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdsample.c#L148-L153
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdsample.c#L180-L216
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdsample.c#L295-L325
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdsample.c#L335-L370
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdsample.c#L381-L429
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdsample.c#L500-L555
/-- Line `y` of a component as long as the image, `width`. The image has `h` times as many columns as the component, which has `count`, and `v` times as many lines. `own` is the line at that place, and `other` its neighbor.
The samples of a lossless file are not weighed, for which `isSmooth` is false. -/
def larger (width h v count y : Nat) (isSmooth : Bool) (own other : Line) : Line :=
  let isWide := isSmooth && 2 < count
  match h, v with
  | 1, 1 => own
  | 2, 1 =>
    if isWide then .make width fun x =>
      let i := x / 2
      if x % 2 = 0 then if i = 0 then own.at_ 0 else (3 * own.at_ i + own.at_ (i - 1) + 1) / 4
      else if i + 1 = count then own.at_ i else (3 * own.at_ i + own.at_ (i + 1) + 2) / 4
    else .make width fun x => own.at_ (x / 2)
  | 1, 2 =>
    let half : UInt32 := if y % 2 = 0 then 1 else 2
    if isSmooth then .make width fun x => (3 * own.at_ x + other.at_ x + half) / 4 else own
  | 2, 2 =>
    if isWide then
      let sums := Line.make count fun i => 3 * own.at_ i + other.at_ i
      .make width fun x =>
        let i := x / 2
        if x % 2 = 0 then if i = 0 then (4 * sums.at_ 0 + 8) / 16 else (3 * sums.at_ i + sums.at_ (i - 1) + 8) / 16
        else if i + 1 = count then (4 * sums.at_ i + 7) / 16 else (3 * sums.at_ i + sums.at_ (i + 1) + 7) / 16
    else .make width fun x => own.at_ (x / 2)
  | _, _ => .make width fun x => own.at_ (x / h)

/-- A sample as one byte or, with more than 8 bits, as two, the higher one first. -/
@[inline] def push (isLong : Bool) (out : ByteArray) (v : UInt32) : ByteArray := if isLong then (out.push (v >>> 8).toUInt8).push v.toUInt8 else out.push v.toUInt8

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdcolor.c#L216-L256
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdcolext.c#L29-L76
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdcolor.c#L410-L454
/-- A line of pixels from the components, each pixel with its samples of `P` bits beside each other: gray, red, green and blue, or cyan, magenta, yellow and black. -/
def converted (colors : Colors) (P width : Nat) (lines : Array Line) (out : ByteArray) : ByteArray :=
  let isLong := 8 < P
  let most : Int64 := 2 ^ P - 1
  let middle : Int64 := 2 ^ (P - 1)
  -- Of a color its red, green and blue, before they are cut to their range.
  let (one, two, three, four) := (lines[0]!, lines.getD 1 default, lines.getD 2 default, lines.getD 3 default)
  let number (l : Line) (x : Nat) : Int64 := (l.at_ x).toUInt64.toInt64
  let red (y r : Int64) : Int64 := y + (91881 * r + 32768) >>> 16
  let green (y b r : Int64) : Int64 := y + (-22554 * b - 46802 * r + 32768) >>> 16
  let blue (y b : Int64) : Int64 := y + (116130 * b + 32768) >>> 16
  let cut (v : Int64) : UInt32 := (if v < 0 then 0 else if most < v then most else v).toUInt64.toUInt32
  match colors with
  | .ycc => Nat.fold width (init := out) fun x _ out =>
    let (y, b, r) := (number one x, number two x - middle, number three x - middle)
    push isLong (push isLong (push isLong out (cut (red y r))) (cut (green y b r))) (cut (blue y b))
  | .ycck => Nat.fold width (init := out) fun x _ out =>
    let (y, b, r) := (number one x, number two x - middle, number three x - middle)
    let out := push isLong (push isLong (push isLong out (cut (most - red y r))) (cut (most - green y b r))) (cut (most - blue y b))
    push isLong out (four.at_ x)
  | _ => match lines.size with
    | 1 => Nat.fold width (init := out) fun x _ out => push isLong out (one.at_ x)
    | 3 => Nat.fold width (init := out) fun x _ out => push isLong (push isLong (push isLong out (one.at_ x)) (two.at_ x)) (three.at_ x)
    | _ => Nat.fold width (init := out) fun x _ out => lines.foldl (init := out) fun out l => push isLong out (l.at_ x)

end Images.Jpeg.Libjpeg
