/-!
# Whole numbers in the place of fractions

Programs count in a unit that is small enough, 1/64 of a pixel or 1/65536, and have whole numbers of it: a product and a quotient is the nearest one, and as many bits are kept as a number has.
-/

namespace Fonts

/-- The integer nearest to a fraction with a denominator above 0; one in the middle goes away from 0. -/
def nearest (n : Int) (d : Nat) : Int := if n ≥ 0 then (2 * n + d) / (2 * d) else -((-2 * n + d) / (2 * d))

/-- The same for a number that is a fraction itself. -/
def nearestOf (x : Rat) : Int := nearest x.num x.den

/-- What 16 bits hold of a number, with its sign. -/
def wrap16 (x : Int) : Int := (x + 0x8000) % 0x10000 - 0x8000

/-- What 32 bits hold of a number, with its sign (`tt_instructions#the-stack/5`), or as many as an engine has. -/
def wrap (x : Int) (bits : Nat := 32) : Int :=
  if -0x80000000 ≤ x ∧ x ≤ 0x7FFFFFFF ∨ bits = 64 ∧ -0x4000000000000000 ≤ x ∧ x ≤ 0x4000000000000000 then x else (x + 2 ^ (bits - 1)) % 2 ^ bits - 2 ^ (bits - 1)

end Fonts
