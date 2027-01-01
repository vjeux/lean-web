import Raster.Binary
import Raster.Elementary

/-!
# Elementary functions of Linux

What the C library of Linux answers in binary32, which programs draw with. Its functions are not the nearest numbers to the
values, and which numbers they are depends on its version and on how it was compiled.

`sinf` and `cosf` as glibc has them from 2.29 on, which programs on Linux call: they come from Arm's Optimized Routines
(`math/sinf.c`, `math/cosf.c`, `math/sincosf.h` and `math/sincosf_data.c`). An angle is brought to within π/4 of 0, and a
polynomial gives the value in binary64, which is then rounded. It misses the nearest number for one angle in eighty or so, by one
unit in the last place.

glibc has these files as `sysdeps/ieee754/flt-32/s_sinf.c` and `s_cosf.c`, compiled more than once. On a processor with AVX2 and
FMA, as nearly all have now, the loader takes the variant in which every product that is added to something is not rounded by
itself (`sysdeps/x86_64/fpu/multiarch/s_sinf-fma.c`). That changes what comes out for 6 sines and 11 cosines of the
2,139,095,040 angles from 0 up. `isFused` says which variant it is.

`powf` comes from the same place, `math/powf.c`, since glibc 2.28, and has the same two variants.

Converted from Arm's Optimized Routines v26.07, from these files:

* <https://github.com/ARM-software/optimized-routines/blob/v26.07/math/sinf.c>
* <https://github.com/ARM-software/optimized-routines/blob/v26.07/math/cosf.c>
* <https://github.com/ARM-software/optimized-routines/blob/v26.07/math/sincosf.h>
* <https://github.com/ARM-software/optimized-routines/blob/v26.07/math/sincosf_data.c>
* <https://github.com/ARM-software/optimized-routines/blob/v26.07/math/powf.c>
* <https://github.com/ARM-software/optimized-routines/blob/v26.07/math/powf_common.h>
* <https://github.com/ARM-software/optimized-routines/blob/v26.07/math/powf_log2_data.c>
* <https://github.com/ARM-software/optimized-routines/blob/v26.07/math/exp2f_data.c>
* <https://github.com/ARM-software/optimized-routines/blob/v26.07/math/log2f.c>
* <https://github.com/ARM-software/optimized-routines/blob/v26.07/math/log2f_data.c>
* <https://github.com/ARM-software/optimized-routines/blob/v26.07/math/exp2f.c>

The arccosine is converted from Sun's fdlibm, as NetBSD has it, from this file:

* <https://github.com/NetBSD/src/blob/b5abee9b3caaa8861ed118253a22fa4d1f8ef171/lib/libm/src/e_acosf.c>
-/

namespace Raster.Libm

/-- A binary64 number by its bits. -/
private def bits (n : UInt64) : Float := .ofBits n

/-- a·b + c, with one rounding or with two. -/
@[inline] def add (isFused : Bool) (a b c : Float) : Float := if isFused then a.fma b c else a * b + c

/-- `sinf_poly`: the sine of an angle between −π/4 and π/4 whose square is `x2`, or its cosine if `isCos`, whose sign `isNegative`
turns around. -/
def poly (isFused : Bool) (x x2 : Float) (isNegative isCos : Bool) : Float32 :=
  let add := add isFused
  if isCos then
    -- the polynomial with every coefficient negated is what the second table has
    let sign (c : Float) : Float := if isNegative then -c else c
    let (c0, c1, c2) := (sign 1, sign (bits 0xBFDFFFFFFD0C621C), sign (bits 0x3FA55553E1068F19))
    let (c3, c4) := (sign (bits 0xBF56C087E89A359D), sign (bits 0x3EF99343027BF8C3))
    let x4 := x2 * x2
    let high := add x2 c4 c3
    let low := add x2 c1 c0
    let x6 := x4 * x2
    narrow (add x6 high (add x4 c2 low))
  else
    let (s1, s2, s3) := (bits 0xBFC555545995A603, bits 0x3F81107605230BC4, bits 0xBF2994EB3774CF24)
    let x3 := x * x2
    let high := add x2 s3 s2
    let x7 := x3 * x2
    narrow (add x7 high (add x3 s1 x))

/-- The first 192 bits of 4/π after the binary point, 32 from each byte on: `__inv_pio4`. -/
def inversePi : Array UInt32 := #[
  0xa2, 0xa2f9, 0xa2f983, 0xa2f9836e, 0xf9836e4e, 0x836e4e44, 0x6e4e4415, 0x4e441529,
  0x441529fc, 0x1529fc27, 0x29fc2757, 0xfc2757d1, 0x2757d1f5, 0x57d1f534, 0xd1f534dd, 0xf534ddc0,
  0x34ddc0db, 0xddc0db62, 0xc0db6295, 0xdb629599, 0x6295993c, 0x95993c43, 0x993c4390, 0x3c439041]

/-- `reduce_fast`: what an angle up to 120 is beyond a multiple of π/2, between −π/4 and π/4, and which multiple. -/
def reduceSmall (isFused : Bool) (x : Float) : Float × Int :=
  -- 2/π, times 2²⁴
  let r := x * bits 0x41645F306DC9C883
  let n := (r.toInt32 + 0x800000) >>> 24
  (add isFused (-Float.ofInt n.toInt) (bits 0x3FF921FB54442D18) x, n.toInt)

/-- `reduce_large`: the same for any other angle, without its sign, by the bits of 4/π that matter for it. -/
def reduceLarge (x : UInt32) : Float × Int :=
  let first := ((x >>> 26) &&& 15).toNat
  let part (i : Nat) : UInt64 := (inversePi[first + i]?.getD 0).toUInt64
  let m := ((x &&& 0xffffff) ||| 0x800000) <<< ((x >>> 23) &&& 7)
  -- only 32 bits of the first product count
  let high := (m * (inversePi[first]?.getD 0)).toUInt64
  let sum := ((m.toUInt64 * part 8) >>> 32 ||| (high <<< 32)) + m.toUInt64 * part 4
  let n := (sum + ((1 : UInt64) <<< 61)) >>> 62
  (Float.ofInt (sum - (n <<< 62)).toInt64.toInt * bits 0x3C1921FB54442D18, n.toNat)

/-- `sinf` and `cosf`, for angles that are not near 0. -/
def far (isFused : Bool) (y : Float32) (isCos : Bool) : Float32 :=
  let top := (y.toBits >>> 20) &&& 0x7ff
  if 0x7F8 ≤ top then .ofBits 0x7FC00000
  else
    let isSmall := top < 0x42F
    let (x, n) := if isSmall then reduceSmall isFused (widen y) else reduceLarge y.toBits
    -- in which quarter the signs are looked up; a large angle has lost its own sign
    let quarter := ((if isSmall then n else n + (y.toBits >>> 31).toNat).emod 4).toNat
    let s : Float := if quarter == 0 || quarter == 3 then 1 else -1
    poly isFused (x * s) (x * x) (2 ≤ quarter) ((n.emod 2 == 1) != isCos)

/-- `sinf` -/
def sin (y : Float32) (isFused : Bool := true) : Float32 :=
  let top := (y.toBits >>> 20) &&& 0x7ff
  if top < 0x398 then y
  else if top < 0x3F4 then let x := widen y; poly isFused x (x * x) false false
  else far isFused y false

/-- `cosf` -/
def cos (y : Float32) (isFused : Bool := true) : Float32 :=
  let top := (y.toBits >>> 20) &&& 0x7ff
  if top < 0x398 then 1
  else if top < 0x3F4 then let x := widen y; poly isFused x (x * x) false true
  else far isFused y true

/-! ## Powers -/

/-- `__powf_log2_data`: for each of 16 parts of a range from about 0.7 to 1.4, a number near 1 / c for its middle c, and log₂ c. -/
def logarithms : Array (UInt64 × UInt64) := #[
  (0x3FF661EC79F8F3BE, 0xBFDEFEC65B963019), (0x3FF571ED4AAF883D, 0xBFDB0B6832D4FCA4), (0x3FF49539F0F010B0, 0xBFD7418B0A1FB77B),
  (0x3FF3C995B0B80385, 0xBFD39DE91A6DCF7B), (0x3FF30D190C8864A5, 0xBFD01D9BF3F2B631), (0x3FF25E227B0B8EA0, 0xBFC97C1D1B3B7AF0),
  (0x3FF1BB4A4A1A343F, 0xBFC2F9E393AF3C9F), (0x3FF12358F08AE5BA, 0xBFB960CBBF788D5C), (0x3FF0953F419900A7, 0xBFAA6F9DB6475FCE),
  (0x3FF0000000000000, 0x0000000000000000), (0x3FEE608CFD9A47AC, 0x3FB338CA9F24F53D), (0x3FECA4B31F026AA0, 0x3FC476A9543891BA),
  (0x3FEB2036576AFCE6, 0x3FCE840B4AC4E4D2), (0x3FE9C2D163A1AA2D, 0x3FD40645F0C6651C), (0x3FE886E6037841ED, 0x3FD88E9C2C1B9FF8),
  (0x3FE767DCF5534862, 0x3FDCE0A44EB17BCC)]

/-- `log2_inline`: the logarithm of a binary32 number to the base 2, by its bits. The exponent of a number that is too small for
it can be below 0 here. -/
def log2 (isFused : Bool) (bits : UInt32) : Float :=
  let add := add isFused
  let above := bits - 0x3F330000
  let (inverse, logarithm) := logarithms[((above >>> 19) % 16).toNat]?.getD (0, 0)
  let exponent := above.toInt32 >>> 23
  let z := widen (.ofBits (bits - (above &&& 0xFF800000)))
  let r := add z (.ofBits inverse) (-1)
  let whole := .ofBits logarithm + Float.ofInt exponent.toInt
  let r2 := r * r
  let y := add (.ofBits 0x3FD27616C9496E0B) r (.ofBits 0xBFD71969A075C67A)
  let p := add (.ofBits 0x3FDEC70A6CA7BADD) r (.ofBits 0xBFE7154748BEF6C8)
  let q := add (.ofBits 0x3FF71547652AB82B) r whole
  add y (r2 * r2) (add p r2 q)

/-- `__exp2f_data`: the bits of 2 to the power i / 32, without i in the exponent. -/
def powers : Array UInt64 := #[
  0x3FF0000000000000, 0x3FEFD9B0D3158574, 0x3FEFB5586CF9890F, 0x3FEF9301D0125B51, 0x3FEF72B83C7D517B, 0x3FEF54873168B9AA,
  0x3FEF387A6E756238, 0x3FEF1E9DF51FDEE1, 0x3FEF06FE0A31B715, 0x3FEEF1A7373AA9CB, 0x3FEEDEA64C123422, 0x3FEECE086061892D,
  0x3FEEBFDAD5362A27, 0x3FEEB42B569D4F82, 0x3FEEAB07DD485429, 0x3FEEA47EB03A5585, 0x3FEEA09E667F3BCD, 0x3FEE9F75E8EC5F74,
  0x3FEEA11473EB0187, 0x3FEEA589994CCE13, 0x3FEEACE5422AA0DB, 0x3FEEB737B0CDC5E5, 0x3FEEC49182A3F090, 0x3FEED503B23E255D,
  0x3FEEE89F995AD3AD, 0x3FEEFF76F2FB5E47, 0x3FEF199BDD85529C, 0x3FEF3720DCEF9069, 0x3FEF5818DCFBA487, 0x3FEF7C97337B9B5F,
  0x3FEFA4AFA2A490DA, 0x3FEFD0765B6E4540]

/-- `exp2_inline`: 2 to the power x, with the sign of a power of a negative number. -/
def exp2 (isFused : Bool) (x : Float) (isNegative : Bool) : Float32 :=
  let add := add isFused
  -- adding this leaves 5 bits after the point
  let shift : Float := .ofBits 0x42E8000000000000
  let shifted := x + shift
  let k := shifted.toBits
  let r := x - (shifted - shift)
  let scale := .ofBits (powers[(k % 32).toNat]?.getD 0 + ((k + if isNegative then 0x10000 else 0) <<< 47))
  let z := add (.ofBits 0x3FAC6AF84B912394) r (.ofBits 0x3FCEBFCE50FAC4F3)
  narrow (add z (r * r) (add (.ofBits 0x3FE62E42FF0C52D6) r 1) * scale)

/-- `log2f`, for numbers above 0. -/
def log2f (x : Float32) (isFused : Bool := true) : Float32 :=
  let add := add isFused
  if x == 1 then 0 else if x.isInf then x else
    let bits := if x.toBits < 0x00800000 then (x * 8388608).toBits - (23 : UInt32) <<< 23 else x.toBits
    let above := bits - 0x3F330000
    let (inverse, logarithm) := logarithms[((above >>> 19) % 16).toNat]?.getD (0, 0)
    let z := widen (.ofBits (bits - (above &&& 0xFF800000)))
    let r := add z (.ofBits inverse) (-1)
    let whole := .ofBits logarithm + Float.ofInt (above.toInt32 >>> 23).toInt
    let r2 := r * r
    let y := add (.ofBits 0x3FDECABF496832E0) r (.ofBits 0xBFE715479FFAE3DE)
    let y := add (.ofBits 0xBFD712B6F70A7E4D) r2 y
    let p := add (.ofBits 0x3FF715475F35C8B8) r whole
    narrow (add y r2 p)

/-- `exp2f`, for numbers between -126 and 128. -/
def exp2f (x : Float32) (isFused : Bool := true) : Float32 := exp2 isFused (widen x) false

/-- `checkint`: whether a number that is finite and not 0 is an integer, and if so whether it is odd. -/
def isOdd (bits : UInt32) : Option Bool :=
  let e := (bits >>> 23) &&& 0xFF
  if e < 0x7F then none
  else if 0x96 < e then some false
  else
    let one := (1 : UInt32) <<< (0x96 - e)
    if bits &&& (one - 1) != 0 then none else some (bits &&& one != 0)

/-- `powf`. Lean has one NaN, and C has signaling ones, too: 1 to the power of such a one, and its power 0, are NaN in C and 1 here.
Skia never passes one on. -/
def pow (x y : Float32) (isFused : Bool := true) : Float32 :=
  let nan : Float32 := .ofBits 0x7FC00000
  let isNegative (z : Float32) : Bool := 0x80000000 ≤ z.toBits
  if y == 0 || x == 1 then 1
  else if x.isNaN || y.isNaN then nan
  else if y.isInf then
    if x.abs == 1 then 1 else if decide (x.abs < 1) != isNegative y then 0 else 1 / 0
  else
    let odd := isOdd y.toBits
    if x == 0 || x.isInf then
      let square := if isNegative x && odd == some true then -(x * x) else x * x
      if isNegative y then 1 / square else square
    else if isNegative x && odd.isNone then nan
    else
      let isNegative := isNegative x && odd == some true
      let signed (z : Float32) : Float32 := if isNegative then -z else z
      let bits := x.abs.toBits
      -- a number that is too small for its exponent gets one below 0
      let bits := if bits < 0x00800000 then (x.abs * 8388608).toBits - (23 : UInt32) <<< 23 else bits
      let z := widen y * log2 isFused bits
      if z ≤ -150 then signed 0
      else if z < -149 then signed (.ofBits 1)
      else if .ofBits 0x405FFFFFFFD1D571 < z then signed (1 / 0)
      else if .ofBits 0x405FFFFFFFA3AAE2 < z then signed largest
      else exp2 isFused z isNegative

/-! ## Arccosines -/

/-- How a C library computes an arccosine in binary32. -/
inductive Arccosine where
  /-- `acosf` of glibc up to 2.40, which comes from Sun's fdlibm. -/
  | fdlibm
  /-- The same, where all of glibc is compiled for processors with FMA, as some systems do. -/
  | fused
  /-- `acosf` of glibc from 2.41 on, which comes from CORE-MATH: the nearest number. -/
  | nearest
deriving DecidableEq, Repr, Inhabited

/-- `acosf` of fdlibm (`e_acosf.c`). -/
def acosWith (isFused : Bool) (x : Float32) : Float32 :=
  let add (a b c : Float32) : Float32 := if isFused then a.fma b c else a * b + c
  let (high, low) : Float32 × Float32 := (.ofBits 0x3FC90FDA, .ofBits 0x33A22168)
  let pi : Float32 := .ofBits 0x40490FDA
  -- how much an arcsine is more than its sine, for the square of the sine
  let ratio (z : Float32) : Float32 :=
    let p := [0x3811EF08, 0x3A4F7F04, 0xBD241146, 0x3E4E0AA8, 0xBEA6B090, 0x3E2AAAAB].foldl
      (fun p c => add z p (.ofBits c)) (0 : Float32)
    let q := [0x3D9DC62E, 0xBF303361, 0x4001572D, 0xC019D139].foldl (fun q c => add z q (.ofBits c)) (0 : Float32)
    z * p / add z q 1
  if x.isNaN || 1 < x.abs then .ofBits 0x7FC00000
  else if x == 1 then 0
  else if x == -1 then pi + 2 * low
  else if x.abs < 0.5 then
    if x.abs.toBits ≤ 0x32800000 then high + low else high - (x - add (-x) (ratio (x * x)) low)
  else if x < 0 then
    let z := (1 + x) * 0.5
    let s := z.sqrt
    pi - 2 * (s + add (ratio z) s (-low))
  else
    let z := (1 - x) * 0.5
    let s := z.sqrt
    let first := Float32.ofBits (s.toBits &&& 0xFFFFF000)
    let rest := add (-first) first z / (s + first)
    2 * (first + add (ratio z) s rest)

/-- `acosf` -/
def acos (x : Float32) (how : Arccosine := .nearest) : Float32 :=
  match how with
  | .fdlibm => acosWith false x
  | .fused => acosWith true x
  | .nearest =>
    if x.isNaN || 1 < x.abs then .ofBits 0x7FC00000
    else match x.toModel.unpack with
      | .finite sign m e _ =>
        let n : Int := if 0 ≤ e + Elementary.precision then m <<< (e + Elementary.precision).toNat
          else m >>> (-(e + Elementary.precision)).toNat
        let angle := Elementary.Wide.arccos (match sign with | .positive => n | .negative => -n)
        .ofModel (.pack (if angle = 0 then .zero .positive else .round .binary32 .positive angle.toNat (-Elementary.precision)))
      | _ => .ofModel (.pack (.round .binary32 .positive (Elementary.Wide.pi / 2).toNat (-Elementary.precision)))

end Raster.Libm
