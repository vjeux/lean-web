import IsoC.Library.Basic

/-!
# <stdbit.h> and <stdckdint.h>

C23 7.18 and 7.20. The functions for the bits of a number are those of the type that their argument has; our header chooses between them for the generic ones (C23 7.18.3p2/2).
-/

namespace IsoC.Library.Bits

/-- The bits of a value, the most significant one first: the place of each is its most significant index (C23 7.18.1p3/1). Read from the other end it is its least significant index (C23 7.18.1p4/1). -/
def bitsOf (width value : Nat) : List Bool := (List.range width).map fun i => value.testBit (width - 1 - i)

/-- How many bits are the same one at the beginning. -/
def run (wanted : Bool) (bits : List Bool) : Nat := (bits.takeWhile (· = wanted)).length

/-- The index of the first such bit, plus 1, and 0 where there is none (C23 7.18.7p2/2, 7.18.8p2/2, 7.18.9p2/2, 7.18.10p2/2). -/
def first (wanted : Bool) (bits : List Bool) : Nat := ((bits.findIdx? (· = wanted)).map (· + 1)).getD 0

/-- What each function does with a value of so many bits. -/
def functions : List (String × (Nat → Nat → Nat)) :=
  let leading (f : List Bool → Nat) : Nat → Nat → Nat := fun width value => f (bitsOf width value)
  let trailing (f : List Bool → Nat) : Nat → Nat → Nat := fun width value => f (bitsOf width value).reverse
  [-- C23 7.18.3p2/1
    ("stdc_leading_zeros", leading (run false)),
    -- C23 7.18.4p2/1
    ("stdc_leading_ones", leading (run true)),
    -- C23 7.18.5p2/1
    ("stdc_trailing_zeros", trailing (run false)),
    -- C23 7.18.6p2/1
    ("stdc_trailing_ones", trailing (run true)),
    -- C23 7.18.7p2/1
    ("stdc_first_leading_zero", leading (first false)),
    -- C23 7.18.8p2/1
    ("stdc_first_leading_one", leading (first true)),
    -- C23 7.18.9p2/1
    ("stdc_first_trailing_zero", trailing (first false)),
    -- C23 7.18.10p2/1
    ("stdc_first_trailing_one", trailing (first true)),
    -- C23 7.18.11p2/1
    ("stdc_count_zeros", leading (·.count false)),
    -- C23 7.18.12p2/1
    ("stdc_count_ones", leading (·.count true)),
    -- C23 7.18.13p2/1
    ("stdc_has_single_bit", leading fun bits => if bits.count true = 1 then 1 else 0),
    -- C23 7.18.14p2/1, 7.18.14p3/1, 7.18.14p3/2
    ("stdc_bit_width", fun _ value => if value = 0 then 0 else 1 + Nat.log2 value),
    -- C23 7.18.15p2/1, 7.18.15p3/1, 7.18.15p3/2
    ("stdc_bit_floor", fun _ value => if value = 0 then 0 else 2 ^ Nat.log2 value),
    -- C23 7.18.16p2/1, 7.18.16p2/2, 7.18.16p3/1: the first power of 2 that is enough, and 0 where the type has none.
    ("stdc_bit_ceil", fun width value => (((List.range width).map (2 ^ ·)).find? (value ≤ ·)).getD 0)]

/-- C23 7.20.2p2/1, 7.20.2p2/2, 7.20.2p5/1 to 7.20.2p5/3: the exact result goes into an object, modulo the number of values that its type has, and what is returned is whether that is another value. The types have been seen to in the
translation. -/
def checked (operator : Int) (rest : Rest) : Lib Bool := do
  let [(.pointer result, .pointer target), (.integer a, _), (.integer b, _)] := rest.arguments | unsupported "7.20.2" 2
  let types ← types
  let integers := types.profile.integers
  let exact := if operator = 0 then a + b else if operator = 1 then a - b else a * b
  let some type := types.tags.integer target | unsupported "7.20.2" 3
  let width := integers.width type
  let wrapped := exact % 2 ^ width
  let wrapped := if integers.isSigned type && 2 ^ (width - 1) ≤ wrapped then wrapped - 2 ^ width else wrapped
  store result target (.integer wrapped)
  return wrapped ≠ exact

/-- The five functions of each name, by the suffix for the type of their argument. -/
def suffixes : List (String × IntegerType) := [("uc", .unsignedChar), ("us", .unsignedShort), ("ui", .unsignedInt), ("ul", .unsignedLong), ("ull", .unsignedLongLong)]

/-- The functions of <stdbit.h> by their names, and those that our generic ones call for an extended type (C23 7.18). -/
def entries : List Entry :=
  (functions.flatMap fun (name, f) =>
      (suffixes.map fun (suffix, type) => entry s!"{name}_{suffix}" fun (value : Nat) => (return f ((← profile).integers.width type) value : Lib Nat))
        -- The type of the argument says how many bits there are.
        ++ [entry s!"__iso_{name}" fun (width value : Nat) => (return f width value : Lib Nat)])
    ++ [entry "__iso_checked" checked]

end IsoC.Library.Bits
