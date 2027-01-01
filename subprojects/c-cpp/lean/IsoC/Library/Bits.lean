import IsoC.Library.Basic

/-!
# <stdbit.h> and <stdckdint.h>

C23 7.18 and 7.20. The functions for the bits of a number are those of the type that their argument has; our header chooses between them for the generic ones (C23 7.18.3p2/2).
-/

namespace IsoC.Library.Bits

/-- How often a bit stands in a row, from one end: `bits` begins with that end. -/
def runOf (own : Bool) (bits : List Bool) : Nat := (bits.takeWhile (· = own)).length

/-- The place of the first such bit from one end, counted from 1, or 0 (C23 7.18.7p2). -/
def firstOf (own : Bool) (bits : List Bool) : Nat := ((bits.findIdx? (· = own)).map (· + 1)).getD 0

/-- The bits from the lowest one on. -/
def bitsOf (width value : Nat) : List Bool := (List.range width).map value.testBit

/-- What each function gives for a width and a value. -/
def functions : List (String × (Nat → Nat → Nat)) :=
  let fromTop (width value : Nat) : List Bool := (bitsOf width value).reverse
  let floor (value : Nat) : Nat := if value = 0 then 0 else 2 ^ Nat.log2 value
  let ceil (width value : Nat) : Nat := let own := if value ≤ 1 then 1 else 2 ^ (Nat.log2 (value - 1) + 1); if own < 2 ^ width then own else 0
  -- C23 7.18.3 to 7.18.16, in their order.
  [("stdc_leading_zeros", fun w v => runOf false (fromTop w v)), ("stdc_leading_ones", fun w v => runOf true (fromTop w v)), ("stdc_trailing_zeros", fun w v => runOf false (bitsOf w v)),
    ("stdc_trailing_ones", fun w v => runOf true (bitsOf w v)), ("stdc_first_leading_zero", fun w v => firstOf false (fromTop w v)), ("stdc_first_leading_one", fun w v => firstOf true (fromTop w v)),
    ("stdc_first_trailing_zero", fun w v => firstOf false (bitsOf w v)), ("stdc_first_trailing_one", fun w v => firstOf true (bitsOf w v)), ("stdc_count_zeros", fun w v => (bitsOf w v).count false),
    ("stdc_count_ones", fun w v => (bitsOf w v).count true), ("stdc_has_single_bit", fun w v => if (bitsOf w v).count true = 1 then 1 else 0), ("stdc_bit_width", fun _ v => if v = 0 then 0 else Nat.log2 v + 1),
    ("stdc_bit_floor", fun _ v => floor v), ("stdc_bit_ceil", fun w v => ceil w v)]

def suffixes : List (String × IntegerType) := [("uc", .unsignedChar), ("us", .unsignedShort), ("ui", .unsignedInt), ("ul", .unsignedLong), ("ull", .unsignedLongLong)]

/-- C23 7.20.2: the exact result, whether the type of the object has it, and what that gets: the same modulo the number of its values. -/
def checked (operator : Int) (rest : Rest) : Lib Bool := do
  let [(result, resultType), (a, typeA), (b, typeB)] := rest.arguments | unsupported "7.20.2" 2
  let types ← types
  let integers := types.profile.integers
  let .pointer target := resultType | undefined "7.20.2" 3
  -- C23 7.20.2p3
  let isSuitable (type : Ty) : Bool := match type.unqualified with
    | .integer (.standard ..) | .integer (.extended ..) => true
    | _ => false
  if !isSuitable typeA || !isSuitable typeB || !isSuitable target || target.qualifiers.isConst then undefined "7.20.2" 3
  let (.integer a, .integer b, .pointer result) := (a, b, result) | unsupported "7.20.2" 2
  let exact := if operator = 0 then a + b else if operator = 1 then a - b else a * b
  let some type := types.tags.integer target | unsupported "7.20.2" 3
  let width := integers.width type
  let wrapped := exact % 2 ^ width
  let wrapped := if integers.isSigned type && 2 ^ (width - 1) ≤ wrapped then wrapped - 2 ^ width else wrapped
  store result target (.integer wrapped)
  return wrapped ≠ exact

def entries : List Entry :=
  (functions.flatMap fun (name, f) => suffixes.map fun (suffix, type) => entry (name ++ "_" ++ suffix) fun (value : Nat) => (return f ((← profile).integers.width type) value : Lib Nat))
    ++ [entry "__iso_ckd" checked]

end IsoC.Library.Bits
