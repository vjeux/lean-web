/- Ported from libjpeg-turbo 3.2.2, and under its licenses, which are in `spec-data/libjpeg-turbo/3.2.2/LICENSE.md` with what is changed. This software is based in part on the work of the Independent JPEG Group. -/
import Images.Jpeg.Libjpeg.Numbers

/-!
# How libjpeg-turbo makes samples

T.81 leaves the arithmetic of the inverse transform to whoever writes a decoder. libjpeg-turbo's accurate transform ("islow") is the one of Loeffler, Ligtenberg and Moschytz with whole numbers: its factors have 13 bits
behind the point, every column is rounded to 2 bits (1 for samples of 12 bits), and then every row to none. So a sample is by 1 another one than the text's here and there.

No sum here comes near the 64 bits that a number has.
-/

namespace Images.Jpeg.Libjpeg

/-- A number as 16 bits have it: what does not fit is lost. -/
@[inline] def short (v : Int64) : Int64 := v.toInt16.toInt64

/-- The nearest number that is not below `-most - 1` nor above `most`. -/
@[inline] def nearestIn (most v : Int64) : Int64 := if v < -most - 1 then -most - 1 else if most < v then most else v

structure Eight where
  (a b c d e f g h : Int64)
deriving Inhabited

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jidctint.c#L252-L314
/-- The transform of eight numbers without its scale: `8^(1/2)` times the exact one, rounded by so many bits, half of the way up. The factors are sums of `2^(1/2) · cos(kπ/16)`, as the nearest integers with 13 bits behind
the point. `add` makes the sums in front of the first factors. -/
@[inline] def eight (add : Int64 → Int64 → Int64) (bits : Int64) (x : Eight) : Eight :=
  -- The even ones: 0 and 4, and 2 and 6 turned by an angle of 6π/16.
  let turned := (x.c + x.g) * 4433
  let (low, high) := (turned - x.g * 15137, turned + x.c * 6270)
  let (sum, difference) := (add x.a x.e <<< 13, add x.a (-x.e) <<< 13)
  let (e0, e1, e2, e3) := (sum + high, difference + low, difference - low, sum - high)
  -- The odd ones.
  let (s73, s51) := (add x.h x.d, add x.f x.b)
  let z5 := (s73 + s51) * 9633
  let (z1, z2) := ((x.h + x.b) * -7373, (x.f + x.d) * -20995)
  let (z3, z4) := (s73 * -16069 + z5, s51 * -3196 + z5)
  let (o3, o2, o1, o0) := (x.h * 2446 + z1 + z3, x.f * 16819 + z2 + z4, x.d * 25172 + z2 + z3, x.b * 12299 + z1 + z4)
  let half : Int64 := 1 <<< (bits - 1)
  let of (v : Int64) : Int64 := (v + half) >>> bits
  ⟨of (e0 + o0), of (e1 + o1), of (e2 + o2), of (e3 + o3), of (e3 - o3), of (e2 - o2), of (e1 - o1), of (e0 - o0)⟩

/-- With registers of 16 bits. -/
def eightShort (bits : Int64) (x : Eight) : Eight := eight (fun a b => short (a + b)) bits x

/-- The same for a column, of which what is too large becomes the largest number that fits. -/
def eightFit (x : Eight) : Eight :=
  let y := eightShort 11 x
  let fit := nearestIn 32767
  ⟨fit y.a, fit y.b, fit y.c, fit y.d, fit y.e, fit y.f, fit y.g, fit y.h⟩

/-- Without such registers. -/
def eightWide (bits : Int64) (x : Eight) : Eight := eight (· + ·) bits x

/-- Lines of samples, one behind the other. -/
abbrev Band := Array UInt32

/-- Put eight samples beside each other. -/
@[inline] def lay (out : Band) (at_ : Nat) (sample : Int64 → UInt32) (x : Eight) : Band :=
  let out := (((out.set! at_ (sample x.a)).set! (at_ + 1) (sample x.b)).set! (at_ + 2) (sample x.c)).set! (at_ + 3) (sample x.d)
  (((out.set! (at_ + 4) (sample x.e)).set! (at_ + 5) (sample x.f)).set! (at_ + 6) (sample x.g)).set! (at_ + 7) (sample x.h)

/-- The samples of a block from its coefficients, `v * 8 + u`: every column goes through `first`, and then every row through `last`. They go to `out`, whose lines have `width` samples, from `at_` on. -/
@[inline] def both (first last : Eight → Eight) (sample : Int64 → UInt32) (value : Nat → Int64) (out : Band) (at_ width : Nat) : Band :=
  let column (u : Nat) : Eight := first ⟨value u, value (8 + u), value (16 + u), value (24 + u), value (32 + u), value (40 + u), value (48 + u), value (56 + u)⟩
  let (p, q, r, s) := (column 0, column 1, column 2, column 3)
  let (t, u, v, w) := (column 4, column 5, column 6, column 7)
  let out := lay out at_ sample (last ⟨p.a, q.a, r.a, s.a, t.a, u.a, v.a, w.a⟩)
  let out := lay out (at_ + width) sample (last ⟨p.b, q.b, r.b, s.b, t.b, u.b, v.b, w.b⟩)
  let out := lay out (at_ + 2 * width) sample (last ⟨p.c, q.c, r.c, s.c, t.c, u.c, v.c, w.c⟩)
  let out := lay out (at_ + 3 * width) sample (last ⟨p.d, q.d, r.d, s.d, t.d, u.d, v.d, w.d⟩)
  let out := lay out (at_ + 4 * width) sample (last ⟨p.e, q.e, r.e, s.e, t.e, u.e, v.e, w.e⟩)
  let out := lay out (at_ + 5 * width) sample (last ⟨p.f, q.f, r.f, s.f, t.f, u.f, v.f, w.f⟩)
  let out := lay out (at_ + 6 * width) sample (last ⟨p.g, q.g, r.g, s.g, t.g, u.g, v.g, w.g⟩)
  lay out (at_ + 7 * width) sample (last ⟨p.h, q.h, r.h, s.h, t.h, u.h, v.h, w.h⟩)

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/simd/x86_64/jidctint-avx2.asm#L289-L292
/-- Whether the block that begins at `base` has numbers in its first row alone. -/
def isFlat (row : ByteArray) (base : Nat) : Bool := go 56
where
  go : Nat → Bool
    | 0 => true
    | k + 1 => if numberAt row (base + 8 + k) = 0 then go k else false

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/simd/x86_64/jidctint-avx2.asm#L117-L236
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/simd/x86_64/jidctint-avx2.asm#L280-L422
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/simd/x86_64/jidctint-sse2.asm#L104-L872
/-- The samples of a block whose coefficients begin at `base` of a row, for samples of 8 bits. Processors do this with registers that have 16 bits for each number in front of the factors (SSE2 and AVX2). For all that an
encoder writes this loses nothing. Of damaged data a product may lose its highest bits, and what is too large between the two steps and behind them becomes the largest number that fits. A block with numbers in its first
row alone has a shorter way, in which it loses them there, too. -/
def samples8 (steps row : ByteArray) (base : Nat) (out : Band) (at_ width : Nat) : Band :=
  let value (k : Nat) : Int64 := (numberAt row (base + k) * numberAt steps k).toInt16.toInt64
  let sample (v : Int64) : UInt32 := (nearestIn 127 v + 128).toUInt64.toUInt32
  if isFlat row base then
    let first (u : Nat) : Int64 := short (4 * value u)
    let line := eightShort 18 ⟨first 0, first 1, first 2, first 3, first 4, first 5, first 6, first 7⟩
    Nat.fold 8 (init := out) fun y _ out => lay out (at_ + y * width) sample line
  else both eightFit (eightShort 18) sample value out at_ width

-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jidctint.c#L194-L436
-- From https://github.com/libjpeg-turbo/libjpeg-turbo/blob/3.2.2/src/jdmaster.c#L448-L470
/-- The same for samples of 12 bits, without such registers. Of a number behind the transform only the lowest 14 bits are looked at, so that it is right from -8192 to 8191. An encoder's numbers are never further out, but
those of damaged data are, and one that is far too large can then come out black instead of white. -/
def samples12 (steps row : ByteArray) (base : Nat) (out : Band) (at_ width : Nat) : Band :=
  let value (k : Nat) : Int64 := (numberAt row (base + k)).toInt16.toInt64 * (numberAt steps k).toInt16.toInt64
  let sample (v : Int64) : UInt32 :=
    let i := (v &&& 16383).toUInt64.toUInt32
    if i < 2048 then i + 2048 else if i < 8192 then 4095 else if i < 14336 then 0 else i - 14336
  both (eightWide 12) (eightWide 17) sample value out at_ width

end Images.Jpeg.Libjpeg
