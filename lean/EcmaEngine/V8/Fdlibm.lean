import Ecma.Notation.Name
import EcmaEngine.Binary64.Bits
import EcmaEngine.Binary64.Sqrt

/-!
# V8's mathematical functions

`Math.sin` and its companions are "implementation-approximated" (§21.3.2), and the `v8` profile answers as V8 does (spec 012 FR8).
These are ports of V8's `src/base/ieee754.cc`, which is adapted from fdlibm. Every operation here is exact binary64
arithmetic with one rounding (`EcmaEngine.Binary64`), as in hardware, so the results agree to the last bit. Names and order of
the steps are those of the C code, and numbers are given by their bits. The C code reads the two 32-bit halves of a Number, its
"high word" and "low word", to compare magnitudes and to cut off digits.

Converted from V8 14.6.202.34, as Node 26.15.1 has it: <https://github.com/nodejs/node/blob/941629326e97614302fbb7094fc4881da338ca26/deps/v8/src/base/ieee754.cc>.

The notices of the original:

> Copyright (C) 1993 by Sun Microsystems, Inc. All rights reserved.
>
> Developed at SunSoft, a Sun Microsystems, Inc. business.
> Permission to use, copy, modify, and distribute this software is freely granted, provided that this notice is preserved.

> The original source code covered by the above license above has been modified significantly by Google Inc.
> Copyright 2016 the V8 project authors. All rights reserved.
>
> Redistribution and use in source and binary forms, with or without modification, are permitted provided that the following
> conditions are met:
>
> * Redistributions of source code must retain the above copyright notice, this list of conditions and the following
>   disclaimer.
> * Redistributions in binary form must reproduce the above copyright notice, this list of conditions and the following
>   disclaimer in the documentation and/or other materials provided with the distribution.
> * Neither the name of Google Inc. nor the names of its contributors may be used to endorse or promote products derived from
>   this software without specific prior written permission.
>
> THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING,
> BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT
> SHALL THE COPYRIGHT OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
> DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
> INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING
> NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
-/

namespace EcmaEngine.V8.Fdlibm

open Binary64 (ofBits toBits sqrt round zero)

set_option exponentiation.threshold 2200

/-! ## Arithmetic as in C -/

local instance : Add Binary64 := ⟨Binary64.add⟩
local instance : Neg Binary64 := ⟨Binary64.neg⟩
local instance : Sub Binary64 := ⟨fun x y => Binary64.add x (Binary64.neg y)⟩
local instance : Mul Binary64 := ⟨Binary64.mul⟩
local instance : Div Binary64 := ⟨Binary64.div⟩

/-- `x < y` -/
def lt (x y : Binary64) : Bool := Binary64.lt x y

/-- `x == 0` -/
def isZero : Binary64 → Bool
  | .finite _ m _ _ => Nat.beq m 0
  | _ => false

/-- Whether the sign bit is set. -/
def isNegative : Binary64 → Bool
  | .nan => false
  | .inf s | .finite s .. => s

def abs : Binary64 → Binary64
  | .nan => .nan
  | .inf _ => .inf false
  | .finite _ m e h => .finite false m e h

/-- An `int` as a `double`. -/
def ofInt : Int → Binary64
  | .ofNat n => round false (n * 2 ^ 1074) 1
  | .negSucc n => round true ((n + 1) * 2 ^ 1074) 1

/-- A `double` as an `int`: towards zero. -/
def truncate : Binary64 → Int
  | .finite s m e _ => Binary64.signed s (Nat.div (m * 2 ^ e) (2 ^ 1074))
  | _ => 0

/-- `floor`, for a `double` that is not negative. -/
def floor (x : Binary64) : Binary64 := ofInt (truncate x)

/-- `scalbn(x, k)`: `x * 2 ^ k` with one rounding. -/
def scalbn (x : Binary64) (k : Int) : Binary64 :=
  match x with
  | .finite s m e _ => match k with
    | .ofNat k => round s (m * 2 ^ e * 2 ^ k) 1
    | .negSucc k => round s (m * 2 ^ e) (2 ^ (k + 1))
  | x => x

/-- The high word of the magnitude: `hx & 0x7FFFFFFF`. It grows with the magnitude. -/
def high (x : Binary64) : Nat := Nat.mod (Nat.div (toBits x) 4294967296) 2147483648

/-- The low word. -/
def low (x : Binary64) : Nat := Nat.mod (toBits x) 4294967296

/-- `INSERT_WORDS` -/
def words (hi lo : Nat) : Binary64 := ofBits (hi * 4294967296 + lo)

/-- `SET_LOW_WORD(x, 0)` -/
def cut (x : Binary64) : Binary64 := ofBits (toBits x - low x)

/-- `SET_HIGH_WORD(x, hi)` -/
def withHigh (x : Binary64) (hi : Nat) : Binary64 := words hi (low x)

def one : Binary64 := ofBits 0x3FF0000000000000
def two : Binary64 := ofBits 0x4000000000000000
def three : Binary64 := ofBits 0x4008000000000000
def half : Binary64 := ofBits 0x3FE0000000000000
def quarter : Binary64 := ofBits 0x3FD0000000000000
def two24 : Binary64 := ofBits 0x4170000000000000
def twon24 : Binary64 := ofBits 0x3E70000000000000
def two54 : Binary64 := ofBits 0x4350000000000000
def two1023 : Binary64 := ofBits 0x7FE0000000000000
def twom1000 : Binary64 := ofBits 0x0170000000000000
/-- 2 ^ k, for a normal Number. -/
def twoTo (k : Int) : Binary64 := words ((1023 + k).toNat * 0x100000) 0

def pi : Binary64 := ofBits 0x400921FB54442D18
def pi_lo : Binary64 := ofBits 0x3CA1A62633145C07
def pio2_hi : Binary64 := ofBits 0x3FF921FB54442D18
def pio2_lo : Binary64 := ofBits 0x3C91A62633145C07
def pio4_hi : Binary64 := ofBits 0x3FE921FB54442D18
def pio4_lo : Binary64 := ofBits 0x3C81A62633145C07
def ln2 : Binary64 := ofBits 0x3FE62E42FEFA39EF
def ln2_hi : Binary64 := ofBits 0x3FE62E42FEE00000
def ln2_lo : Binary64 := ofBits 0x3DEA39EF35793C76
def invln2 : Binary64 := ofBits 0x3FF71547652B82FE
def o_threshold : Binary64 := ofBits 0x40862E42FEFA39EF

/-! ## The remainder by π/2 -/

/-- 396 hexadecimal digits of 2/π, 24 bits each. -/
def two_over_pi : List Nat :=
  [0xA2F983, 0x6E4E44, 0x1529FC, 0x2757D1, 0xF534DD, 0xC0DB62, 0x95993C, 0x439041, 0xFE5163, 0xABDEBB, 0xC561B7, 0x246E3A,
   0x424DD2, 0xE00649, 0x2EEA09, 0xD1921C, 0xFE1DEB, 0x1CB129, 0xA73EE8, 0x8235F5, 0x2EBB44, 0x84E99C, 0x7026B4, 0x5F7E41,
   0x3991D6, 0x398353, 0x39F49C, 0x845F8B, 0xBDF928, 0x3B1FF8, 0x97FFDE, 0x05980F, 0xEF2F11, 0x8B5A0A, 0x6D1F6D, 0x367ECF,
   0x27CB09, 0xB74F46, 0x3F669E, 0x5FEA2D, 0x7527BA, 0xC7EBE5, 0xF17B3D, 0x0739F7, 0x8A5292, 0xEA6BFB, 0x5FB11F, 0x8D5D08,
   0x560330, 0x46FC7B, 0x6BABF0, 0xCFBC20, 0x9AF436, 0x1DA9E3, 0x91615E, 0xE61B08, 0x659985, 0x5F14A0, 0x68408D, 0xFFD880,
   0x4D7327, 0x310606, 0x1556CA, 0x73A8C9, 0x60E27B, 0xC08C6B]

/-- The high words of the first 32 multiples of π/2. -/
def npio2_hw : List Nat :=
  [0x3FF921FB, 0x400921FB, 0x4012D97C, 0x401921FB, 0x401F6A7A, 0x4022D97C, 0x4025FDBB, 0x402921FB, 0x402C463A, 0x402F6A7A,
   0x4031475C, 0x4032D97C, 0x40346B9C, 0x4035FDBB, 0x40378FDB, 0x403921FB, 0x403AB41B, 0x403C463A, 0x403DD85A, 0x403F6A7A,
   0x40407E4C, 0x4041475C, 0x4042106C, 0x4042D97C, 0x4043A28C, 0x40446B9C, 0x404534AC, 0x4045FDBB, 0x4046C6CB, 0x40478FDB,
   0x404858EB, 0x404921FB]

/-- π/2 in parts of 24 bits. -/
def PIo2 : List Binary64 :=
  [ofBits 0x3FF921FB40000000, ofBits 0x3E74442D00000000, ofBits 0x3CF8469880000000, ofBits 0x3B78CC5160000000,
   ofBits 0x39F01B8380000000]

def invpio2 : Binary64 := ofBits 0x3FE45F306DC9C883
def pio2_1 : Binary64 := ofBits 0x3FF921FB54400000
def pio2_1t : Binary64 := ofBits 0x3DD0B4611A626331
def pio2_2 : Binary64 := ofBits 0x3DD0B4611A600000
def pio2_2t : Binary64 := ofBits 0x3BA3198A2E037073
def pio2_3 : Binary64 := ofBits 0x3BA3198A2E000000
def pio2_3t : Binary64 := ofBits 0x397B839A252049C1

/-- `f[k]`: the digits of 2/π from `jv - jx` on, 0 before the first. -/
def fAt (jx jv k : Nat) : Binary64 :=
  match Nat.blt (jv + k) jx with
  | true => zero false
  | false => ofInt (two_over_pi.getD (jv + k - jx) 0)

/-- `q[i]`: the sum of `x[j] * f[jx + i - j]`. -/
def qAt (x : List Binary64) (jx jv i : Nat) : Binary64 :=
  (x.foldl (fun s xj => (s.1 + xj * fAt jx jv (jx + i - s.2), s.2 + 1)) (zero false, 0)).1

/-- "distill q[] into iq[] reversingly": the parts of 24 bits, the lowest first, and what is left above them. -/
def distill (q : Nat → Binary64) : (j : Nat) → (z : Binary64) → List Int × Binary64
  | 0, z => ([], z)
  | j + 1, z =>
    let fw := ofInt (truncate (twon24 * z))
    let r := distill q j (q j + fw)
    (truncate (z - two24 * fw) :: r.1, r.2)

/-- "compute 1-q": the parts of the complement, and whether any was not 0. -/
def complement : (carry : Bool) → List Int → Bool × List Int
  | carry, [] => (carry, [])
  | carry, j :: iq => match carry, decide (j = 0) with
    | false, true => let r := complement false iq; (r.1, 0 :: r.2)
    | false, false => let r := complement true iq; (r.1, (0x1000000 - j) :: r.2)
    | true, _ => let r := complement true iq; (r.1, (0xFFFFFF - j) :: r.2)

/-- What the reduction of a large argument gives before the last multiplication by π/2. -/
structure Reduced where
  n : Int
  /-- 0, or not 0 where the remainder is counted from the next multiple. -/
  ih : Int
  /-- The parts of the fraction, the lowest first. -/
  iq : List Int
  z : Binary64

/-- The number of zeros at the end. -/
def lastZeros (iq : List Int) : Nat := (iq.reverse.takeWhile (· == 0)).length

/-- The part of __kernel_rem_pio2 between `recompute:` and "need recomputation": `jz` parts, more of them while all that were
computed are 0. -/
def reduce (x : List Binary64) (jx jv : Nat) (q0 : Int) : (fuel jz : Nat) → Reduced
  | 0, _ => ⟨0, 0, [], zero false⟩
  | fuel + 1, jz =>
    let q := qAt x jx jv
    let (iq, z) := distill q jz (q jz)
    let z := scalbn z q0
    let z := z - ofBits 0x4020000000000000 * floor (z * ofBits 0x3FC0000000000000)
    let n := truncate z
    let z := z - ofInt n
    let last := iq.getLastD 0
    let (n, last, ih) : Int × Int × Int :=
      if q0 > 0 then
        let i := last / 2 ^ (24 - q0).toNat
        let last := last - i * 2 ^ (24 - q0).toNat
        (n + i, last, last / 2 ^ (23 - q0).toNat)
      else if q0 = 0 then (n, last, last / 0x800000)
      else (n, last, if lt z half then 0 else 2)
    let iq := iq.dropLast ++ [last]
    let (n, iq, z) := if ih > 0 then
        let (carry, iq) := complement false iq
        let last := iq.getLastD 0
        let last := if q0 = 1 then last % 0x800000 else if q0 = 2 then last % 0x400000 else last
        let z := if ih = 2 then
            let z := one - z
            if carry then z - scalbn one q0 else z
          else z
        (n + 1, iq.dropLast ++ [last], z)
      else (n, iq, z)
    if isZero z && (iq.drop 4).all (· == 0) then
      -- "k = no. of terms needed"
      reduce x jx jv q0 fuel (jz + 1 + lastZeros (iq.take 4))
    else ⟨n, ih, iq, z⟩

/-- `__kernel_rem_pio2(x, y, e0, nx, 2, two_over_pi)`: the last three bits of the multiple of π/2 below the number whose parts
of 24 bits are `x`, and the remainder in two parts. -/
def kernel_rem_pio2 (x : List Binary64) (e0 : Int) : Int × Binary64 × Binary64 :=
  let jx := x.length - 1
  let jv := (Int.tdiv (e0 - 3) 24).toNat
  let q0 := e0 - 24 * (jv + 1)
  let r := reduce x jx jv q0 20 4
  let (iq, q0) := if isZero r.z then
      let zeros := lastZeros r.iq
      (r.iq.take (r.iq.length - zeros), q0 - 24 * (zeros + 1))
    else
      let z := scalbn r.z (-q0)
      if lt z two24 then (r.iq ++ [truncate z], q0)
      else
        let fw := ofInt (truncate (twon24 * z))
        (r.iq ++ [truncate (z - two24 * fw), truncate fw], q0 + 24)
  -- "convert integer "bit" chunk to floating-point value": the highest part first.
  let q := (iq.reverse.foldl (fun s i => (s.1 ++ [s.2 * ofInt i], s.2 * twon24)) ([], scalbn one q0)).1
  -- "compute PIo2[0,...,jp]*q[jz,...,0]"
  let fq := (List.range q.length).map fun t =>
    ((List.range (Nat.min 4 t + 1)).foldl (fun fw k => fw + PIo2.getD k (zero false) * q.getD (t - k) (zero false)) (zero false))
  let fw := fq.reverse.foldl (· + ·) (zero false)
  let y0 := if r.ih = 0 then fw else -fw
  let fw := (fq.drop 1).foldl (· + ·) (fq.headD (zero false) - fw)
  (r.n % 8, y0, if r.ih = 0 then fw else -fw)

/-- `__ieee754_rem_pio2`: the multiple of π/2 nearest to `x`, or its last bits, and the remainder in two parts. -/
def rem_pio2 (x : Binary64) : Int × Binary64 × Binary64 :=
  let ix := high x
  let neg := isNegative x
  if ix ≤ 0x3FE921FB then (0, x, zero false)
  else if ix < 0x4002D97C then
    if neg then
      let z := x + pio2_1
      if ix ≠ 0x3FF921FB then
        let y0 := z + pio2_1t
        (-1, y0, (z - y0) + pio2_1t)
      else
        let z := z + pio2_2
        let y0 := z + pio2_2t
        (-1, y0, (z - y0) + pio2_2t)
    else
      let z := x - pio2_1
      if ix ≠ 0x3FF921FB then
        let y0 := z - pio2_1t
        (1, y0, (z - y0) - pio2_1t)
      else
        let z := z - pio2_2
        let y0 := z - pio2_2t
        (1, y0, (z - y0) - pio2_2t)
  else if ix ≤ 0x413921FB then
    let t := abs x
    let n := truncate (t * invpio2 + half)
    let fn := ofInt n
    let r := t - fn * pio2_1
    let w := fn * pio2_1t
    let y0 := r - w
    let j := ix / 0x100000
    let lost (y : Binary64) : Int := (j : Int) - (high y / 0x100000 : Nat)
    let (r, w, y0) :=
      if n < 32 ∧ ix ≠ npio2_hw.getD (n.toNat - 1) 0 then (r, w, y0)
      else if lost y0 > 16 then
        let t := r
        let w := fn * pio2_2
        let r := t - w
        let w := fn * pio2_2t - ((t - r) - w)
        let y0 := r - w
        if lost y0 > 49 then
          let t := r
          let w := fn * pio2_3
          let r := t - w
          let w := fn * pio2_3t - ((t - r) - w)
          (r, w, r - w)
        else (r, w, y0)
      else (r, w, y0)
    let y1 := (r - y0) - w
    if neg then (-n, -y0, -y1) else (n, y0, y1)
  else if ix ≥ 0x7FF00000 then (0, .nan, .nan)
  else
    let e0 : Int := (ix / 0x100000 : Nat) - 1046
    let z := words (ix - e0.toNat * 0x100000 + (-e0).toNat * 0x100000) (low x)
    let tx0 := ofInt (truncate z)
    let z := (z - tx0) * two24
    let tx1 := ofInt (truncate z)
    let tx2 := (z - tx1) * two24
    let tx := if !isZero tx2 then [tx0, tx1, tx2] else if !isZero tx1 then [tx0, tx1] else [tx0]
    let (n, y0, y1) := kernel_rem_pio2 tx e0
    if neg then (-n, -y0, -y1) else (n, y0, y1)

/-! ## Sine, cosine, tangent -/

/-- The cosine of `x + y`, for `|x|` up to π/4 and its tail `y`. -/
def kernel_cos (x y : Binary64) : Binary64 :=
  let C1 := ofBits 0x3FA555555555554C
  let C2 := ofBits 0xBF56C16C16C15177
  let C3 := ofBits 0x3EFA01A019CB1590
  let C4 := ofBits 0xBE927E4F809C52AD
  let C5 := ofBits 0x3E21EE9EBDB4B1C4
  let C6 := ofBits 0xBDA8FAE9BE8838D4
  let ix := high x
  if ix < 0x3E400000 then one
  else
    let z := x * x
    let r := z * (C1 + z * (C2 + z * (C3 + z * (C4 + z * (C5 + z * C6)))))
    if ix < 0x3FD33333 then one - (half * z - (z * r - x * y))
    else
      let qx := if ix > 0x3FE90000 then ofBits 0x3FD2000000000000 else words (ix - 0x00200000) 0
      let iz := half * z - qx
      let a := one - qx
      a - (iz - (z * r - x * y))

/-- The sine of `x + y`, for `|x|` up to π/4; `y` is 0 when `tail` is false. -/
def kernel_sin (x y : Binary64) (tail : Bool) : Binary64 :=
  let S1 := ofBits 0xBFC5555555555549
  let S2 := ofBits 0x3F8111111110F8A6
  let S3 := ofBits 0xBF2A01A019C161D5
  let S4 := ofBits 0x3EC71DE357B1FE7D
  let S5 := ofBits 0xBE5AE5E68A2B9CEB
  let S6 := ofBits 0x3DE5D93A5ACFD57C
  if high x < 0x3E400000 then x
  else
    let z := x * x
    let v := z * x
    let r := S2 + z * (S3 + z * (S4 + z * (S5 + z * S6)))
    if tail then x - ((z * (half * y - v * r) - y) - v * S1) else x + v * (S1 + z * r)

/-- The tangent of `x + y`, for `|x|` up to π/4, or -1 over it when `inverse`. -/
def kernel_tan (x y : Binary64) (inverse : Bool) : Binary64 :=
  let T0 := ofBits 0x3FD5555555555563
  let T1 := ofBits 0x3FC111111110FE7A
  let T2 := ofBits 0x3FABA1BA1BB341FE
  let T3 := ofBits 0x3F9664F48406D637
  let T4 := ofBits 0x3F8226E3E96E8493
  let T5 := ofBits 0x3F6D6D22C9560328
  let T6 := ofBits 0x3F57DBC8FEE08315
  let T7 := ofBits 0x3F4344D8F2F26501
  let T8 := ofBits 0x3F3026F71A8D1068
  let T9 := ofBits 0x3F147E88A03792A6
  let T10 := ofBits 0x3F12B80F32F0A7E9
  let T11 := ofBits 0xBEF375CBDB605373
  let T12 := ofBits 0x3EFB2A7074BF7AD4
  let ix := high x
  let neg := isNegative x
  -- -1 / (x + r), with more digits than a division has
  let inverted (w v z : Binary64) : Binary64 :=
    let a := -one / w
    let t := cut a
    let s := one + t * z
    t + a * (s + t * v)
  if ix < 0x3E300000 then
    if isZero x && inverse then one / abs x
    else if !inverse then x
    else
      let w := x + y
      let z := cut w
      inverted w (y - (z - x)) z
  else
    let isLarge := decide (ix ≥ 0x3FE59428)
    let (x, y) := if isLarge then
        let (x, y) := if neg then (-x, -y) else (x, y)
        ((pio4_hi - x) + (pio4_lo - y), zero false)
      else (x, y)
    let z := x * x
    let w := z * z
    let r := T1 + w * (T3 + w * (T5 + w * (T7 + w * (T9 + w * T11))))
    let v := z * (T2 + w * (T4 + w * (T6 + w * (T8 + w * (T10 + w * T12)))))
    let s := z * x
    let r := y + z * (s * (r + v) + y)
    let r := r + T0 * s
    let w := x + r
    if isLarge then
      let v := if inverse then -one else one
      (if neg then -one else one) * (v - two * (x - (w * w / (w + v) - r)))
    else if !inverse then w
    else
      let z := cut w
      inverted w (r - (z - x)) z

def sin (x : Binary64) : Binary64 :=
  let ix := high x
  if ix ≤ 0x3FE921FB then kernel_sin x (zero false) false
  else if ix ≥ 0x7FF00000 then .nan
  else
    let (n, y0, y1) := rem_pio2 x
    match (n % 4).toNat with
    | 0 => kernel_sin y0 y1 true
    | 1 => kernel_cos y0 y1
    | 2 => -kernel_sin y0 y1 true
    | _ => -kernel_cos y0 y1

def cos (x : Binary64) : Binary64 :=
  let ix := high x
  if ix ≤ 0x3FE921FB then kernel_cos x (zero false)
  else if ix ≥ 0x7FF00000 then .nan
  else
    let (n, y0, y1) := rem_pio2 x
    match (n % 4).toNat with
    | 0 => kernel_cos y0 y1
    | 1 => -kernel_sin y0 y1 true
    | 2 => -kernel_cos y0 y1
    | _ => kernel_sin y0 y1 true

def tan (x : Binary64) : Binary64 :=
  let ix := high x
  if ix ≤ 0x3FE921FB then kernel_tan x (zero false) false
  else if ix ≥ 0x7FF00000 then .nan
  else
    let (n, y0, y1) := rem_pio2 x
    kernel_tan y0 y1 (n % 2 == 1)

/-! ## Their inverses -/

/-- The quotient of the two polynomials that asin and acos have in common, for `t`. -/
def asin_ratio (t : Binary64) : Binary64 :=
  let pS0 := ofBits 0x3FC5555555555555
  let pS1 := ofBits 0xBFD4D61203EB6F7D
  let pS2 := ofBits 0x3FC9C1550E884455
  let pS3 := ofBits 0xBFA48228B5688F3B
  let pS4 := ofBits 0x3F49EFE07501B288
  let pS5 := ofBits 0x3F023DE10DFDF709
  let qS1 := ofBits 0xC0033A271C8A2D4B
  let qS2 := ofBits 0x40002AE59C598AC8
  let qS3 := ofBits 0xBFE6066C1B8D0159
  let qS4 := ofBits 0x3FB3B8C5B12E9282
  let p := t * (pS0 + t * (pS1 + t * (pS2 + t * (pS3 + t * (pS4 + t * pS5)))))
  let q := one + t * (qS1 + t * (qS2 + t * (qS3 + t * qS4)))
  p / q

def acos (x : Binary64) : Binary64 :=
  let ix := high x
  let neg := isNegative x
  if ix ≥ 0x3FF00000 then
    if ix = 0x3FF00000 ∧ low x = 0 then
      if neg then pi + two * pio2_lo else zero false
    else .nan
  else if ix < 0x3FE00000 then
    if ix ≤ 0x3C600000 then pio2_hi + pio2_lo
    else
      let r := asin_ratio (x * x)
      pio2_hi - (x - (pio2_lo - x * r))
  else if neg then
    let z := (one + x) * half
    let s := sqrt z
    let w := asin_ratio z * s - pio2_lo
    pi - two * (s + w)
  else
    let z := (one - x) * half
    let s := sqrt z
    let df := cut s
    let c := (z - df * df) / (s + df)
    let w := asin_ratio z * s + c
    two * (df + w)

def asin (x : Binary64) : Binary64 :=
  let ix := high x
  if ix ≥ 0x3FF00000 then
    if ix = 0x3FF00000 ∧ low x = 0 then x * pio2_hi + x * pio2_lo else .nan
  else if ix < 0x3FE00000 then
    if ix < 0x3E400000 then x
    else x + x * asin_ratio (x * x)
  else
    let w := one - abs x
    let t := w * half
    let r := asin_ratio t
    let s := sqrt t
    let t := if ix ≥ 0x3FEF3333 then pio2_hi - (two * (s + s * r) - pio2_lo)
      else
        let w := cut s
        let c := (t - w * w) / (s + w)
        let p := two * s * r - (pio2_lo - two * c)
        let q := pio4_hi - two * w
        pio4_hi - (p - q)
    if isNegative x then -t else t

def atan (x : Binary64) : Binary64 :=
  let ix := high x
  let neg := isNegative x
  let series (x : Binary64) : Binary64 :=
    let z := x * x
    let w := z * z
    let s1 := z * (ofBits 0x3FD555555555550D + w * (ofBits 0x3FC24924920083FF + w * (ofBits 0x3FB745CDC54C206E +
      w * (ofBits 0x3FB10D66A0D03D51 + w * (ofBits 0x3FA97B4B24760DEB + w * ofBits 0x3F90AD3AE322DA11)))))
    let s2 := w * (ofBits 0xBFC999999998EBC4 + w * (ofBits 0xBFBC71C6FE231671 + w * (ofBits 0xBFB3B0F2AF749A6D +
      w * (ofBits 0xBFADDE2D52DEFD9A + w * ofBits 0xBFA2B4442C6A6C2F))))
    x * (s1 + s2)
  if ix ≥ 0x44100000 then
    match x with
    | .nan => .nan
    | _ => if neg then -pio2_hi - pio2_lo else pio2_hi + pio2_lo
  else if ix < 0x3FDC0000 then
    if ix < 0x3E400000 then x else x - series x
  else
    let x := abs x
    let one5 := ofBits 0x3FF8000000000000
    let (hi, lo, x) :=
      if ix < 0x3FE60000 then (ofBits 0x3FDDAC670561BB4F, ofBits 0x3C7A2B7F222F65E2, (two * x - one) / (two + x))
      else if ix < 0x3FF30000 then (pio4_hi, pio4_lo, (x - one) / (x + one))
      else if ix < 0x40038000 then (ofBits 0x3FEF730BD281F69B, ofBits 0x3C7007887AF0CBBD, (x - one5) / (one + one5 * x))
      else (pio2_hi, pio2_lo, -one / x)
    let z := hi - ((series x - lo) - x)
    if neg then -z else z

def atan2 (y x : Binary64) : Binary64 :=
  let ix := high x
  let iy := high y
  let isLeft := isNegative x
  let signed (z : Binary64) : Binary64 := if isNegative y then -z else z
  match x, y with
  | .nan, _ | _, .nan => .nan
  | x, y =>
    if isZero y then signed (if isLeft then pi else zero false)
    else if isZero x then signed pio2_hi
    else if ix = 0x7FF00000 then
      if iy = 0x7FF00000 then signed (if isLeft then three * pio4_hi else pio4_hi)
      else signed (if isLeft then pi else zero false)
    else if iy = 0x7FF00000 then signed pio2_hi
    else
      let k := Int.fdiv ((iy : Int) - ix) 0x100000
      if k > 60 then signed (pio2_hi + half * pi_lo)
      else
        let z := if isLeft ∧ k < -60 then zero false else atan (abs (y / x))
        match isLeft, isNegative y with
        | false, false => z
        | false, true => -z
        | true, false => pi - (z - pi_lo)
        | true, true => (z - pi_lo) - pi

/-! ## Exponential and logarithms -/

def exp (x : Binary64) : Binary64 :=
  let P1 := ofBits 0x3FC555555555553E
  let P2 := ofBits 0xBF66C16C16BEBD93
  let P3 := ofBits 0x3F11566AAF25DE2C
  let P4 := ofBits 0xBEBBBD41C5D26BF1
  let P5 := ofBits 0x3E66376972BEA4D0
  let hx := high x
  let neg := isNegative x
  match x with
  | .nan => .nan
  | .inf true => zero false
  | .inf false => .inf false
  | x =>
    if lt o_threshold x then .inf false
    else if lt x (ofBits 0xC0874910D52D3051) then zero false
    else if hx < 0x3E300000 then one + x
    else if hx = 0x3FF00000 ∧ low x = 0 ∧ !neg then ofBits 0x4005BF0A8B145769
    else
      let (hi, lo, k) : Binary64 × Binary64 × Int :=
        if hx > 0x3FD62E42 then
          if hx < 0x3FF0A2B2 then if neg then (x + ln2_hi, -ln2_lo, -1) else (x - ln2_hi, ln2_lo, 1)
          else
            let k := truncate (invln2 * x + if neg then -half else half)
            let t := ofInt k
            (x - t * ln2_hi, t * ln2_lo, k)
        else (zero false, zero false, 0)
      let x := if k = 0 then x else hi - lo
      let t := x * x
      let c := x - t * (P1 + t * (P2 + t * (P3 + t * (P4 + t * P5))))
      if k = 0 then one - ((x * c) / (c - two) - x)
      else
        let y := one - ((lo - (x * c) / (two - c)) - hi)
        if k = 1024 then y * two * two1023
        else if k ≥ -1021 then y * twoTo k
        else y * twoTo (k + 1000) * twom1000

def Lg1 : Binary64 := ofBits 0x3FE5555555555593
def Lg2 : Binary64 := ofBits 0x3FD999999997FA04
def Lg3 : Binary64 := ofBits 0x3FD2492494229359
def Lg4 : Binary64 := ofBits 0x3FCC71C51D8E78AF
def Lg5 : Binary64 := ofBits 0x3FC7466496CB03DE
def Lg6 : Binary64 := ofBits 0x3FC39A09D078C69F
def Lg7 : Binary64 := ofBits 0x3FC2F112DF3E5244

/-- The two sums of the series that the logarithms have in common, added. -/
def log_series (z : Binary64) : Binary64 :=
  let w := z * z
  let t1 := w * (Lg2 + w * (Lg4 + w * Lg6))
  let t2 := z * (Lg1 + w * (Lg3 + w * (Lg5 + w * Lg7)))
  t2 + t1

/-- A positive Number as `2 ^ k` times one near 1: `k`, that one, and the digits of the high word. -/
def split (x : Binary64) : Int × Binary64 × Nat :=
  let (k, x) : Int × Binary64 := if high x < 0x00100000 then (-54, x * two54) else (0, x)
  let hx := high x
  let k := k + (hx / 0x100000 : Nat) - 1023
  let hx := hx % 0x100000
  if hx + 0x95F64 < 0x100000 then (k, withHigh x (hx + 0x3FF00000), hx)
  else (k + 1, withHigh x (hx + 0x3FE00000), hx)

/-- The special cases of the logarithms, and `f` for the others. -/
def logOf (f : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  match x with
  | .nan => .nan
  | .inf false => .inf false
  | .inf true => .nan
  | .finite s m _ _ => match m, s with
    | 0, _ => .inf true
    | _ + 1, true => .nan
    | _ + 1, false => f x

def log : Binary64 → Binary64 := logOf fun x =>
  let (k, x, hx) := split x
  let f := x - one
  let dk := ofInt k
  if (2 + hx) % 0x100000 < 3 then
    if isZero f then
      if k = 0 then zero false else dk * ln2_hi + dk * ln2_lo
    else
      let R := f * f * (half - ofBits 0x3FD5555555555555 * f)
      if k = 0 then f - R else dk * ln2_hi - ((R - dk * ln2_lo) - f)
  else
    let s := f / (two + f)
    let R := log_series (s * s)
    if 0x6147A ≤ hx ∧ hx ≤ 0x6B851 then
      let hfsq := half * f * f
      if k = 0 then f - (hfsq - s * (hfsq + R)) else dk * ln2_hi - ((hfsq - (s * (hfsq + R) + dk * ln2_lo)) - f)
    else if k = 0 then f - s * (f - R)
    else dk * ln2_hi - ((s * (f - R) - dk * ln2_lo) - f)

def log1p (x : Binary64) : Binary64 :=
  let ax := high x
  let neg := isNegative x
  let isSmall := decide (ax < 0x3FDA827A) || neg
  if isSmall && decide (ax ≥ 0x3FF00000) then
    if ax = 0x3FF00000 ∧ low x = 0 then .inf true else .nan
  else if ax ≥ 0x7FF00000 then x + x
  else if ax < 0x3E200000 then
    if ax < 0x3C900000 then x else x - x * x * half
  else
    let (k, f, c, hu) : Int × Binary64 × Binary64 × Nat :=
      if isSmall ∧ (!neg ∨ ax ≤ 0x3FD2BEC4) then (0, x, zero false, 1)
      else
        let (u, k, c) : Binary64 × Int × Binary64 :=
          if ax < 0x43400000 then
            let u := one + x
            let k : Int := (high u / 0x100000 : Nat) - 1023
            (u, k, (if k > 0 then one - (u - x) else x - (u - one)) / u)
          else (x, (ax / 0x100000 : Nat) - 1023, zero false)
        let hu := high u % 0x100000
        if hu < 0x6A09E then (k, withHigh u (hu + 0x3FF00000) - one, c, hu)
        else (k + 1, withHigh u (hu + 0x3FE00000) - one, c, (0x00100000 - hu) / 4)
    let dk := ofInt k
    let hfsq := half * f * f
    if hu = 0 then
      if isZero f then
        if k = 0 then zero false else dk * ln2_hi + (c + dk * ln2_lo)
      else
        let R := hfsq * (one - ofBits 0x3FE5555555555555 * f)
        if k = 0 then f - R else dk * ln2_hi - ((R - (dk * ln2_lo + c)) - f)
    else
      let s := f / (two + f)
      let z := s * s
      let R := z * (Lg1 + z * (Lg2 + z * (Lg3 + z * (Lg4 + z * (Lg5 + z * (Lg6 + z * Lg7))))))
      if k = 0 then f - (hfsq - s * (hfsq + R)) else dk * ln2_hi - ((hfsq - (s * (hfsq + R) + (dk * ln2_lo + c))) - f)

def log2 : Binary64 → Binary64 := logOf fun x =>
  if high x = 0x3FF00000 ∧ low x = 0 then zero false
  else
    let ivln2hi := ofBits 0x3FF7154765200000
    let ivln2lo := ofBits 0x3DE705FC2EEFA200
    let (k, x, _) := split x
    let y := ofInt k
    let f := x - one
    let hfsq := half * f * f
    let s := f / (two + f)
    let r := s * (hfsq + log_series (s * s))
    let hi := cut (f - hfsq)
    let lo := (f - hi) - hfsq + r
    let val_hi := hi * ivln2hi
    let val_lo := (lo + hi) * ivln2lo + lo * ivln2hi
    let w := y + val_hi
    (val_lo + ((y - w) + val_hi)) + w

def log10 : Binary64 → Binary64 := logOf fun x =>
  if high x = 0x3FF00000 ∧ low x = 0 then zero false
  else
    let (k, x) : Int × Binary64 := if high x < 0x00100000 then (-54, x * two54) else (0, x)
    let hx := high x
    let k := k + (hx / 0x100000 : Nat) - 1023
    let i : Nat := if k < 0 then 1 else 0
    let y := ofInt (k + i)
    let x := withHigh x (hx % 0x100000 + (0x3FF - i) * 0x100000)
    let z := y * ofBits 0x3D59FEF311F12B36 + ofBits 0x3FDBCB7B1526E50E * log x
    z + y * ofBits 0x3FD34413509F6000

def expm1 (x : Binary64) : Binary64 :=
  let Q1 := ofBits 0xBFA11111111110F4
  let Q2 := ofBits 0x3F5A01A019FE5585
  let Q3 := ofBits 0xBF14CE199EAADBB7
  let Q4 := ofBits 0x3ED0CFCA86E65239
  let Q5 := ofBits 0xBE8AFDB76E09C32D
  let hx := high x
  let neg := isNegative x
  match x with
  | .nan => .nan
  | .inf true => -one
  | .inf false => .inf false
  | x =>
    if hx ≥ 0x4043687A ∧ neg then -one
    else if lt o_threshold x then .inf false
    else if hx < 0x3C900000 then x
    else
      let (x, c, k) : Binary64 × Binary64 × Int :=
        if hx > 0x3FD62E42 then
          let (hi, lo, k) : Binary64 × Binary64 × Int :=
            if hx < 0x3FF0A2B2 then if neg then (x + ln2_hi, -ln2_lo, -1) else (x - ln2_hi, ln2_lo, 1)
            else
              let k := truncate (invln2 * x + if neg then -half else half)
              let t := ofInt k
              (x - t * ln2_hi, t * ln2_lo, k)
          let x := hi - lo
          (x, (hi - x) - lo, k)
        else (x, zero false, 0)
      let hfx := half * x
      let hxs := x * hfx
      let r1 := one + hxs * (Q1 + hxs * (Q2 + hxs * (Q3 + hxs * (Q4 + hxs * Q5))))
      let t := three - r1 * hfx
      let e := hxs * ((r1 - t) / (ofBits 0x4018000000000000 - x * t))
      if k = 0 then x - (x * e - hxs)
      else
        let e := (x * (e - c) - c) - hxs
        if k = -1 then half * (x - e) - half
        else if k = 1 then
          if lt x (-quarter) then -two * (e - (x + half)) else one + two * (x - e)
        else if k ≤ -2 ∨ k > 56 then
          let y := one - (e - x)
          (if k = 1024 then y * two * two1023 else y * twoTo k) - one
        else if k < 20 then (words (0x3FF00000 - 0x200000 / 2 ^ k.toNat) 0 - (e - x)) * twoTo k
        else ((x - (e + twoTo (-k))) + one) * twoTo k

/-! ## Hyperbolic functions and their inverses -/

def sinh (x : Binary64) : Binary64 :=
  let h := if lt x (zero false) then -half else half
  let ax := abs x
  if lt ax (ofBits 0x4036000000000000) then
    if lt ax (ofBits 0x3E30000000000000) then x
    else
      let t := expm1 ax
      if lt ax one then h * (two * t - t * t / (t + one)) else h * (t + t / (t + one))
  else if lt ax (ofBits 0x40862E4200000000) then h * exp ax
  else if !lt (ofBits 0x408633CE8FB9F87D) ax && lt ax (.inf false) then
    let w := exp (half * ax)
    let t := h * w
    t * w
  else x * ofBits 0x7FAC7B1F3CAC7433

def cosh (x : Binary64) : Binary64 :=
  let ix := high x
  let ax := abs x
  if ix < 0x3FD62E43 then
    let t := expm1 ax
    let w := one + t
    if ix < 0x3C800000 then w else one + (t * t) / (w + w)
  else if ix < 0x40360000 then
    let t := exp ax
    half * t + half / t
  else if ix < 0x40862E42 then half * exp ax
  else if ix < 0x7FF00000 && !lt (ofBits 0x408633CE8FB9F87D) ax then
    let w := exp (half * ax)
    let t := half * w
    t * w
  else if ix ≥ 0x7FF00000 then x * x
  else .inf false

def tanh (x : Binary64) : Binary64 :=
  let ix := high x
  let neg := isNegative x
  match x with
  | .nan => .nan
  | x =>
    if ix ≥ 0x40360000 then if neg then -one else one
    else if ix < 0x3E300000 then x
    else
      let z := if ix ≥ 0x3FF00000 then
          let t := expm1 (two * abs x)
          one - two / (t + two)
        else
          let t := expm1 (-two * abs x)
          (-t) / (t + two)
      if neg then -z else z

def asinh (x : Binary64) : Binary64 :=
  let ix := high x
  if ix ≥ 0x7FF00000 then x + x
  else if ix < 0x3E300000 then x
  else
    let t := abs x
    let w := if ix > 0x41B00000 then log t + ln2
      else if ix > 0x40000000 then log (two * t + one / (sqrt (x * x + one) + t))
      else
        let s := x * x
        log1p (t + s / (one + sqrt (one + s)))
    if isNegative x then -w else w

def acosh (x : Binary64) : Binary64 :=
  let hx := high x
  if isNegative x || decide (hx < 0x3FF00000) then .nan
  else if hx ≥ 0x7FF00000 then x + x
  else if hx ≥ 0x41B00000 then log x + ln2
  else if hx = 0x3FF00000 ∧ low x = 0 then zero false
  else if hx > 0x40000000 then
    let t := x * x
    log (two * x - one / (x + sqrt (t - one)))
  else
    let t := x - one
    log1p (t + sqrt (two * t + t * t))

def atanh (x : Binary64) : Binary64 :=
  let ix := high x
  let neg := isNegative x
  if ix > 0x3FF00000 ∨ (ix = 0x3FF00000 ∧ low x ≠ 0) then .nan
  else if ix = 0x3FF00000 then .inf neg
  else if ix < 0x3E300000 then x
  else
    let x := abs x
    let t := if ix < 0x3FE00000 then
        let t := x + x
        half * log1p (t + t * x / (one - x))
      else half * log1p ((x + x) / (one - x))
    if neg then -t else t

/-! ## Roots -/

def cbrt (x : Binary64) : Binary64 :=
  let hx := high x
  let sign := if isNegative x then 0x80000000 else 0
  if hx ≥ 0x7FF00000 then x + x
  else if isZero x then x
  else
    let P0 := ofBits 0x3FFE03E60F61E692
    let P1 := ofBits 0xBFFE28E092F02420
    let P2 := ofBits 0x3FF9F1604A49D6C2
    let P3 := ofBits 0xBFE844CBBEE751D9
    let P4 := ofBits 0x3FC2B000D4E4EDD7
    let t := if hx < 0x00100000 then words (sign + high (two54 * x) / 3 + 696219795) 0
      else words (sign + hx / 3 + 715094163) 0
    let r := (t * t) * (t / x)
    let t := t * ((P0 + r * (P1 + r * P2)) + ((r * r) * r) * (P3 + r * P4))
    let bits := toBits t + 0x80000000
    let t := ofBits (bits - bits % 0x40000000)
    let r := x / (t * t)
    let r := (r - t) / ((t + t) + r)
    t + t * r

/-- Math.hypot, from the magnitudes of the arguments: up to three have a formula of their own, and more take Kahan's
summation. -/
def hypot (xs : List Binary64) : Binary64 :=
  let max := xs.foldl (fun a b => if lt a b then b else a) (zero false)
  if isZero max then zero false
  else match xs with
    | [a] => a
    | [a, b] => sqrt ((a / max) * (a / max) + (b / max) * (b / max)) * max
    | [a, b, c] =>
      let powerA := (a / max) * (a / max)
      let powerB := (b / max) * (b / max)
      let compensation := (powerA + powerB) - powerA - powerB
      let powerC := (c / max) * (c / max) - compensation
      sqrt (powerA + powerB + powerC) * max
    | xs =>
      let r := xs.foldl (fun s x =>
        let n := x / max
        let summand := n * n - s.2
        let preliminary := s.1 + summand
        (preliminary, (preliminary - s.1) - summand)) (zero false, zero false)
      sqrt r.1 * max

/-- What V8 answers for a function of the Math object and the Numbers it is given (§21.3.2). `Math.pow` is not here: V8 leaves
it to the C library of the platform. -/
def mathFunction (f : Ecma.Name) (xs : List Binary64) : Option Binary64 :=
  match xs with
  | [y, x] => match Nat.beq f n%"%Math.atan2%" with
    | true => some (atan2 y x)
    | false => numbers f xs
  | [x] => match one? f with
    | some g => some (g x)
    | none => numbers f xs
  | xs => numbers f xs
where
  /-- Math.hypot takes any number of them. -/
  numbers (f : Ecma.Name) (xs : List Binary64) : Option Binary64 :=
    match Nat.beq f n%"%Math.hypot%" with
    | true => some (hypot (xs.map abs))
    | false => none
  one? (f : Ecma.Name) : Option (Binary64 → Binary64) :=
    ([(n%"%Math.acos%", acos), (n%"%Math.acosh%", acosh), (n%"%Math.asin%", asin), (n%"%Math.asinh%", asinh),
      (n%"%Math.atan%", atan), (n%"%Math.atanh%", atanh), (n%"%Math.cbrt%", cbrt), (n%"%Math.cos%", cos),
      (n%"%Math.cosh%", cosh), (n%"%Math.exp%", exp), (n%"%Math.expm1%", expm1), (n%"%Math.log%", log),
      (n%"%Math.log1p%", log1p), (n%"%Math.log10%", log10), (n%"%Math.log2%", log2), (n%"%Math.sin%", sin),
      (n%"%Math.sinh%", sinh), (n%"%Math.tan%", tan), (n%"%Math.tanh%", tanh)].find? fun e => Nat.beq e.1 f).map (·.2)

end EcmaEngine.V8.Fdlibm
