import Fonts.Cff.Table

/-!
# The matrices of a font as engines have them

FreeType and skrifa take the numbers of a FontMatrix to 1/65536, with one power of ten for all six, and then divide them by the last scale: what is left is a matrix that does not scale, and how many units an em
has. Something is lost on the way, and with two matrices a good deal, so it is done here step by step as they do it (`cffparse.c`, `cffobjs.c`, `cffgload.c` and `ftcalc.c` of FreeType, `transform.rs` and `num.rs`
of read-fonts). What the texts say of matrices is `Table.matrix?`.
-/

namespace Fonts.Cff

/-- Such a matrix: its coefficients in 1/65536, its offset in 1/65536 or, once it is normal, in units, and how many of its units an em has. -/
structure ScaledMatrix where
  matrix : FontMatrix := ⟨0x10000, 0, 0, 0x10000, 0, 0⟩
  units : Int
deriving Repr, DecidableEq, Inhabited

namespace ScaledMatrix

/-- How many bits of a number are kept: FreeType has 64 and skrifa 32. -/
private def cut (r : Rounding) (x : Int) : Int := wrap x (if r = .freeType then 64 else 32)

/-- `x * y / z`, the nearest whole number. By 0 it is the largest one that 32 bits hold. -/
private def mulDiv (r : Rounding) (x y z : Int) : Int :=
  let size := if z = 0 then 0x7FFFFFFF else nearest (x * y).natAbs z.natAbs
  cut r (if (x < 0) ≠ ((y < 0) ≠ (z < 0)) then -size else size)

/-- How many digits a fraction has behind the point, if it ends. -/
private def places (x : Rat) : Nat := go (x.den.log2 + 1) 0
where
  go : (fuel k : Nat) → Nat
    | 0, k => k
    | fuel + 1, k => if (x * 10 ^ k).den = 1 then k else go fuel (k + 1)

/-- A number of a FontMatrix, as precise as 1/65536 allows, and the power of ten that it stands for times that. Of its digits nine or ten count. Zeros at its end would make it more precise, and the value of a number
does not tell them. -/
private def precise (x : Rat) : Int × Int :=
  let sign := if x < 0 then -1 else 1
  if x.den = 1 then (x.num * 0x10000, if x.num ≤ 0x7FFF then 0 else 1)
  else
    let behind := places x
    let digits := (Nat.toDigits 10 (x * 10 ^ behind).num.natAbs).map fun c => c.toNat - 48
    -- what is before the first digit, as a power of ten
    let before : Int := digits.length - behind
    let (number, length) : Nat × Nat := digits.foldl (init := (0, 0)) fun (n, k) digit =>
      if n ≥ 0xCCCCCCC ∨ (k : Int) - max before 0 ≥ 9 then (n, k) else (10 * n + digit, k + 1)
    let over (k : Nat) : Int := sign * nearest (number * 0x10000) (10 ^ k)
    if length ≤ 5 then if number > 0x7FFF then (over 1, before - length + 1) else (over 0, before - length)
    else if number / 10 ^ (length - 5) > 0x7FFF then (over (length - 4), before - 4) else (over (length - 5), before - 5)

/-- Whether a matrix makes nearly a line, or a point, of everything. skrifa looks at 12 bits of its numbers alone. -/
private def isFlat (r : Rounding) (m : FontMatrix) : Bool :=
  let all := [m.a, m.b, m.c, m.d].map (·.num)
  let largest := all.foldl (fun most x => most ||| x.natAbs) 0
  let shift := if r = .skrifa then largest.log2 - 12 else 0
  match all.map (·.shiftRight shift) with
  | [a, b, c, d] => largest = 0 || decide (largest > 0x7FFFFFFF ∨ 32 * ((a * d - c * b).natAbs : Int) ≤ a * a + b * b + c * c + d * d)
  | _ => true

/-- A matrix with one power of ten for all of its numbers, the largest that one of them has; `none` when they are too far from each other, or it is flat. -/
private def ofMatrix? (r : Rounding) (m : FontMatrix) : Option ScaledMatrix :=
  let all := [m.a, m.b, m.c, m.d, m.tx, m.ty].map precise
  let powers := (all.filter (·.1 ≠ 0)).map (·.2)
  match powers.max?, powers.min?, all with
  | some most, some least, [a, b, c, d, tx, ty] =>
    let own (x : Int × Int) : Rat := nearest x.1 (10 ^ (most - x.2).toNat)
    let matrix : FontMatrix := ⟨own a, own b, own c, own d, own tx, own ty⟩
    if most < -9 ∨ most > 0 ∨ most - least > 9 ∨ isFlat r matrix then none else some { matrix, units := 10 ^ (-most).toNat }
  | _, _, _ => none

/-- The same with a last scale of 1, or with the one before it when that is 0. The offset is cut to units. -/
private def normal (r : Rounding) (m : ScaledMatrix) : ScaledMatrix :=
  let { a, b, c, d, tx, ty } := m.matrix
  let scale := if d ≠ 0 then d.num.natAbs else b.num.natAbs
  let over (x : Rat) : Rat := if scale = 0x10000 then x else mulDiv r x.num 0x10000 scale
  let whole (x : Rat) : Rat := (over x / 0x10000).floor
  { matrix := ⟨over a, over b, over c, over d, whole tx, whole ty⟩, units := if scale = 0x10000 then m.units else mulDiv r m.units 0x10000 scale }

/-- What the matrix of a Font DICT and that of the Top DICT do together. The offset of the second one is lost. -/
private def after (r : Rounding) (top sub : ScaledMatrix) : ScaledMatrix :=
  let scale := if top.units > 1 ∧ sub.units > 1 then min top.units sub.units else 1
  let (m, n) := (top.matrix, sub.matrix)
  let sum (x y z w : Rat) : Rat := cut r (mulDiv r x.num y.num (cut r (0x10000 * scale)) + mulDiv r z.num w.num (cut r (0x10000 * scale)))
  { matrix := ⟨sum m.a n.a m.c n.b, sum m.b n.a m.d n.b, sum m.a n.c m.c n.d, sum m.b n.c m.d n.d, sum n.tx m.a n.ty m.c, sum n.tx m.b n.ty m.d⟩, units := mulDiv r sub.units top.units scale }

/-- Where a point goes that is whole, as all of a charstring are without hints: the two products are whole for themselves. `scale` is what the units of `head` say beside those of the matrix. -/
def apply (m : ScaledMatrix) (scale : Rat) (x y : Rat) : Rat × Rat :=
  let times (k x : Rat) : Rat := nearest (k.num * x.num) 0x10000
  (scale * (times m.matrix.a x + times m.matrix.c y + m.matrix.tx), scale * (times m.matrix.b x + times m.matrix.d y + m.matrix.ty))

end ScaledMatrix

/-- The matrix of a glyph in an engine, and by how much its units are larger than those of `head`. Both engines take one in a Font DICT of `CFF2`, too, which the text does not know.

FreeType goes by the units of the font and by those of a Font DICT beside those of the Top DICT, and skrifa by those of the matrix beside those of the font. A matrix that is flat, or has numbers too far from each
other, is none for skrifa. For FreeType it changes nothing, in units that are an em each. By a matrix that enlarges the units can become 0, for which skrifa's numbers overflow; that is not done here. -/
def Table.scaledMatrix? (t : Table) (unitsPerEm glyph : Nat) : Read (Option (ScaledMatrix × Rat)) := do
  let r : Rounding := t.rounding
  let read (d : Dict) : Read (Option ScaledMatrix) := match d.get? TopDict.FontMatrix with
    | none => return none
    | some numbers => do
      let own := ScaledMatrix.ofMatrix? r (← FontMatrix.ofNumbers numbers t.cff2)
      return if r = .freeType then some (own.getD { units := 1 }) else own
  let hasParts := t.isCid || t.cff2
  let top? := (← read t.top).map (ScaledMatrix.normal r)
  let sub? ← if hasParts then read (← t.font glyph).dict else pure none
  let own? : Option ScaledMatrix := match top?, sub? with
    | some top, some sub => some (ScaledMatrix.normal r (ScaledMatrix.after r top sub))
    | none, some sub => some (ScaledMatrix.normal r sub)
    -- FreeType cuts the offset once more in each Font DICT
    | some top, none => some (if r = .freeType ∧ hasParts then ScaledMatrix.normal r top else top)
    | none, none => none
  let some own := own? | return none
  let units : Int := if r ≠ .freeType then unitsPerEm else if hasParts then (top?.map (·.units)).getD unitsPerEm else own.units
  -- both can be 0, for a matrix that enlarges: FreeType asks for no scale when they are the same
  return some (own, if units = own.units then 1 else units / own.units)

end Fonts.Cff
