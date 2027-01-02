import Codecs.C.Machine
import Raster.Conversion
import Raster.Elementary
import Raster.Real.Elementary
import Raster.Real.Format

/-!
# Numbers with a point in a program in C

`codecs-c` makes a `float` a `Float32` of Lean and a `double` a `Float`, whose sums, products and quotients Lean defines by what IEEE 754 says of them: binary32 and binary64, each
rounded to the nearest number. That is C as most compilers have it, where nothing is worked out with more digits than its type has (C17, 5.2.4.2.2: `FLT_EVAL_METHOD` is 0).

Of the functions of `math.h` C says only what they are in mathematics. What they give here is the binary64 number that is nearest to that, which is what a library of C aims at, and mostly
gives, too.
-/

namespace Codecs.C

open Raster

/-- A `float`. -/
@[inline] def f32 (at_ : UInt32) : M Float32 := return .ofBits (← u32 at_)

@[inline] def putF32 (at_ : UInt32) (value : Float32) : M Unit := put32 at_ value.toBits

/-- A `double`. -/
@[inline] def f64 (at_ : UInt32) : M Float := return .ofBits (← u64 at_)

@[inline] def putF64 (at_ : UInt32) (value : Float) : M Unit := put64 at_ value.toBits

/-- A `float` as a `double`, which is the same number. -/
@[inline] def widen (x : Float32) : Float := Raster.widen x

/-- A `double` as a `float`: the nearest one. -/
@[inline] def narrow (x : Float) : Float32 := Raster.narrow x

/-- `sqrt`, which IEEE 754 rounds like a quotient. -/
@[inline] def squareRoot (x : Float) : Float := x.sqrt

/-- `fabs` -/
@[inline] def distance (x : Float) : Float := x.abs

/-- `cos` -/
def cosine (x : Float) : Float := Elementary.cos x

/-- The binary64 number in the middle of two bounds that are closer to each other than its last digit. -/
def nearest (bounds : Option Real.Interval) (or : Float) : Float := match bounds with
  | some own => .ofBits (Real.binary64.bitsOf (Real.binary64.nearest own.middle)).toUInt64
  | none => or

/-- The number that a finite one is. -/
def exactly (x : Float) : Option Dyadic := Real.binary64.ofBits x.toBits.toNat

/-- `exp`. What is too great for binary64 is infinite, and what is too small is 0. -/
def exponential (x : Float) : Float := match exactly x with
  | some own =>
    if 1024 < own then .ofBits 0x7FF0000000000000 else if own < -1100 then 0
    else if own = 0 then 1 else nearest (Real.exp 128 own) .nan
  | none => if x < 0 then 0 else x

/-- `log`. Of 0 it is infinite, and of a negative number it is none. -/
def logarithm (x : Float) : Float := match exactly x with
  | some own =>
    if own = 0 then .ofBits 0xFFF0000000000000 else if own < 0 then .nan else if own = 1 then 0 else nearest (Real.ln 128 own) .nan
  | none => if x < 0 then .nan else x

/-- `atan2`: the angle of the point (x, y), from -π to π. Of a 0 it is one with the sign of `y`. -/
def angle (y x : Float) : Float := match exactly y, exactly x with
  | some b, some a => if b = 0 && 0 ≤ a then y else nearest (Real.arctan2 128 b a) 0
  | _, _ => .nan

/-- `floor` -/
def floorOf (x : Float) : Float := match exactly x with
  | some own =>
    let down := Real.floor own
    if down = 0 then (if x < 0 || x.toBits = 0x8000000000000000 then -0.0 else 0) else .ofBits (Real.binary64.bitsOf (Real.binary64.nearest (down : Dyadic))).toUInt64
  | none => x

end Codecs.C
