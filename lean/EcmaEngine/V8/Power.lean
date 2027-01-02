import EcmaEngine.Binary64.Bits
import EcmaEngine.Binary64.Sqrt
import EcmaEngine.V8.Libm

/-!
# V8's powers

V8 computes `x ** 2` as a product and `x ** 0.5` as a square root, "to match the optimizing compilers' behavior", and leaves every
other power to the `pow` of the platform's C library (`src/numbers/ieee754.cc`), which is glibc's for Node on Linux.

Converted from V8 14.6.202.34, as Node 26.15.1 has it: <https://github.com/nodejs/node/blob/941629326e97614302fbb7094fc4881da338ca26/deps/v8/src/numbers/ieee754.cc>.

Copyright 2011 the V8 project authors. All rights reserved. V8's license is in `spec-data/v8/`.
-/

namespace EcmaEngine.V8

open Binary64

/-- _x_ to the power _y_, for finite Numbers that are not 0, with an integer _y_ for a negative _x_. -/
def power (x y : Binary64) : Binary64 :=
  match Nat.beq (toBits y) 0x4000000000000000, Nat.beq (toBits y) 0x3FE0000000000000 with
  | true, _ => mul x x
  | _, true => sqrt x
  | _, _ => Libm.pow x y

/-- _x_, _y_ and _x_ to the power _y_ in V8, by their bits. -/
def powers : List (Nat × Nat × Nat) := [
  -- 1.1 ** 2 and 2 ** 0.5
  (0x3FF199999999999A, 0x4000000000000000, 0x3FF35C28F5C28F5D), (0x4000000000000000, 0x3FE0000000000000, 0x3FF6A09E667F3BCD),
  -- 10 ** 23, which is not the Number nearest to the power, 7 ** -1 and (-3) ** 33
  (0x4024000000000000, 0x4037000000000000, 0x44B52D02C7E14AF7), (0x401C000000000000, 0xBFF0000000000000, 0x3FC2492492492492),
  (0xC008000000000000, 0x4040800000000000, 0xC333BFEFA65ABB83),
  -- 2 ** 0.3, 1.1 ** -0.7 and 1234.5 ** (1 / 3)
  (0x4000000000000000, 0x3FD3333333333333, 0x3FF3B2C47BFF8329), (0x3FF199999999999A, 0xBFE6666666666666, 0x3FEDEF4959EBE7C6),
  (0x40934A0000000000, 0x3FD5555555555555, 0x402574760CDA2E38),
  -- a subnormal result, one near the largest Number, and the smallest Number to the power 0.25
  (0x4000000000000000, 0xC090920000000000, 0x0000000000002D41), (0x4024000000000000, 0x4073440000000000, 0x7FEFA788589D81D3),
  (0x0000000000000001, 0x3FD0000000000000, 0x2F26A09E667F3BCD),
  -- 2 ** 1e-20, 0.5 ** 1e300 and (-2) ** 1e300
  (0x4000000000000000, 0x3BC79CA10C924223, 0x3FF0000000000000), (0x3FE0000000000000, 0x7E37E43C8800759C, 0),
  (0xC000000000000000, 0x7E37E43C8800759C, 0x7FF0000000000000)]

/-- spec 012 FR8 (§6.1.6.1.3, §21.3.2.27): powers as V8 computes them, to the last bit. -/
theorem powers_as_v8_computes_them :
    (powers.all fun (x, y, z) => Nat.beq (toBits (power (ofBits x) (ofBits y))) z) = true := by decide +kernel

end EcmaEngine.V8
