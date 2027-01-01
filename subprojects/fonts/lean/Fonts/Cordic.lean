/-!
# Lengths in FreeType

FreeType measures a vector by CORDIC: it turns it onto an axis in 22 steps that need only shifts, each of which makes it a little longer, and has it shorter by all of them at the end. The result can be a step
beside the nearest one, and is the same on every machine.
-/

namespace Fonts

/-- How long a vector is for FreeType, in the unit of its coordinates. It counts with 30 bits of them. -/
def cordicLength (x y : Int) : Int :=
  if x = 0 then y.natAbs
  else if y = 0 then x.natAbs
  else
    let bits := Nat.log2 (x.natAbs ||| y.natAbs)
    let wide (a : Int) : Int := a * 2 ^ (29 - bits) / 2 ^ (bits - 29)
    let (x, y) := (wide x, wide y)
    -- into the quarter around the x axis
    let (x, y) := if y > x then (if y > -x then (y, -x) else (-x, -y)) else if y < -x then (-y, x) else (x, y)
    let (x, _) := (List.range' 1 22).foldl (init := (x, y)) fun (x, y) i =>
      let (a, b) := ((y + 2 ^ (i - 1)) / 2 ^ i, (x + 2 ^ (i - 1)) / 2 ^ i)
      if y > 0 then (x + a, y - b) else (x - a, y + b)
    let long : Int := (x * 0xDBD95B16 + 0x40000000) / 2 ^ 32
    if bits < 29 then (long + 2 ^ (28 - bits)) / 2 ^ (29 - bits) else long * 2 ^ (bits - 29)

end Fonts
