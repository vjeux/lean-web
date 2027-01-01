import Raster.Binary

/-!
# Skia's numbers

Skia's scan converter computes in 32-bit integers with a fixed binary point: `Fixed` has 16 bits after the point (`SkFixed`
in `include/private/SkFixed.h`), `Dot6` has 6 (`SkFDot6` in `src/core/SkFDot6.h`). Both are Lean's `Int32`, whose arithmetic
wraps around and whose `>>>` keeps the sign, as Skia's does on every machine it is built for.

A number that goes from one format to another is cut off, not rounded, unless a function says so.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/include/private/SkFixed.h>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/include/private/SkSafe32.h>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkFDot6.h>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkAnalyticEdge.cpp>
-/

namespace Raster.Skia

/-- A number with 16 bits after the binary point. -/
abbrev Fixed := Int32

/-- A number with 6 bits after the binary point. -/
abbrev Dot6 := Int32

/-- `SK_Fixed1`. -/
def one : Fixed := 65536

/-- `SK_MaxS32`. -/
def maxInt : Int32 := 2147483647

/-- `SK_MinS32`. -/
def minInt : Int32 := -2147483648

/-- `Sk64_pin_to_s32`. -/
def pin (x : Int64) : Int32 :=
  if x < minInt.toInt64 then minInt else if maxInt.toInt64 < x then maxInt else x.toInt32

/-- `Sk32_sat_add`. -/
def satAdd (a b : Int32) : Int32 :=
  pin (a.toInt64 + b.toInt64)

/-- `Sk32_sat_sub`. -/
def satSub (a b : Int32) : Int32 :=
  pin (a.toInt64 - b.toInt64)

/-- `SkAbs32`. -/
def abs (x : Int32) : Int32 :=
  if x < 0 then -x else x

/-- `SkFixedMul`. -/
def mul (a b : Fixed) : Fixed :=
  ((a.toInt64 * b.toInt64) >>> 16).toInt32

/-- `SkFixedDiv`. -/
def div (a b : Int32) : Fixed :=
  pin ((a.toInt64 <<< 16) / b.toInt64)

/-- `SkIntToFixed`. -/
def ofInt (n : Int32) : Fixed :=
  n <<< 16

/-- `SkFixedFloorToInt`. -/
def floorInt (x : Fixed) : Int32 :=
  x >>> 16

/-- `SkFixedCeilToInt`. -/
def ceilInt (x : Fixed) : Int32 :=
  (x + 65535) >>> 16

/-- `SkFixedRoundToInt`. -/
def roundInt (x : Fixed) : Int32 :=
  (x + 32768) >>> 16

/-- `SkFixedFloorToFixed`. -/
def floorFixed (x : Fixed) : Fixed :=
  x &&& -65536

/-- `SkFixedCeilToFixed`. -/
def ceilFixed (x : Fixed) : Fixed :=
  (x + 65535) &&& -65536

/-- `SkFixedRoundToFixed`. -/
def roundFixed (x : Fixed) : Fixed :=
  (x + 32768) &&& -65536

/-- `SkFixedToFDot6`. -/
def toDot6 (x : Fixed) : Dot6 :=
  x >>> 10

/-- `SkFDot6ToFixed`. -/
def ofDot6 (x : Dot6) : Fixed :=
  x <<< 10

/-- `SkFDot6Round`. -/
def roundDot6 (x : Dot6) : Int32 :=
  (x + 32) >>> 6

/-- `SkFDot6Div`. -/
def divDot6 (a b : Dot6) : Fixed :=
  if -32768 ≤ a ∧ a ≤ 32767 then (a <<< 16) / b else div a b

/-- `quick_inverse` in `src/core/SkAnalyticEdge.cpp`, whose table has 2²² / x for x up to 1024. -/
def quickInverse (x : Dot6) : Fixed :=
  if x == 0 then 0 else 4194304 / x

/-- `quick_div`: a quotient through `quickInverse` where that is precise enough. -/
def quickDiv (a b : Dot6) : Fixed :=
  if 8 ≤ abs b ∧ abs b < 1024 ∧ abs a < 4096 then (a * quickInverse b) >>> 6 else divDot6 a b

/-- `SkCLZ`: how many leading bits of a number are zero. -/
def leadingZeros (x : Int32) : Int32 :=
  if x < 0 then 0 else (32 - (if x == 0 then 0 else x.toInt.toNat.log2 + 1 : Nat)).toInt32

/-- `SkAnalyticEdge::SnapY`: the nearest quarter. -/
def snapY (y : Fixed) : Fixed :=
  (y + 8192) &&& -16384

/-- A value between two others, as `std::clamp`. -/
def clampTo (x low high : Int32) : Int32 :=
  if x < low then low else if high < x then high else x

/-! ## From and to floating point -/

/-- The conversion of C++ from a number to an integer, which cuts off what is after the point. -/
def truncate (x : Float32) : Int32 :=
  x.toInt32

/-- What `sk_float_saturate2int` allows. -/
def saturate (n : Int) : Int32 :=
  (max (-2147483520) (min 2147483520 n)).toInt32

/-- `sk_float_floor2int`. A number that is not finite is the largest or the smallest one. -/
def floor2int (x : Float32) : Int32 :=
  if x.isFinite then saturate (floor x) else if x < 0 then -2147483520 else 2147483520

/-- `sk_float_ceil2int`. -/
def ceil2int (x : Float32) : Int32 :=
  if x.isFinite then saturate (-floor (-x)) else if x < 0 then -2147483520 else 2147483520

end Raster.Skia
