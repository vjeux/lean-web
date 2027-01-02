import Fonts.Gen.Cff
import Fonts.Cff.Operators
import Fonts.Table.Head
import Fonts.Variations.Store

/-!
# The Compact Font Format

`CFF ` holds a font of Adobe Technical Note #5176 (version 1 of the format, section numbers are those of the note),
`CFF2` one of the OpenType chapter of that name. Both are made of INDEXes, which are arrays of objects of any size,
and DICTs, which are lists of operators with numbers before them.
-/

namespace Fonts

namespace Cff

/-! ## INDEX -/

/-- An array of objects (§5; CFF2, "INDEX data"). Offset 1 is the first byte of the object data. -/
structure Index where
  bytes : Bytes
  count : Nat
  offsetSize : Nat
  /-- Where the array of offsets is. -/
  offsets : Nat
  /-- The byte before the object data. -/
  base : Nat
deriving Inhabited

namespace Index

/-- The row of the standard's table for CFF2. -/
def layouts : List Layout := [{ page := "cff2", caption := "INDEX table", name := "INDEX", rows := [
  ("uint32", "count"), ("uint8", "offsetSize"), ("Offset8 or Offset16 or Offset24 or Offset32", "offsets[count+1]"), ("uint8", "data[variable]")] }]

/-- An INDEX without objects. -/
def empty : Index := default

/-- An offset of 1 to 4 bytes.
[`cff2#index-data/8`, `cff2/INDEX table/1`] -/
def readOffset (b : Bytes) (size offset : Nat) : Read Nat :=
  match size with
  | 1 => b.u8 offset
  | 2 => b.u16 offset
  | 3 => b.u24 offset
  | 4 => b.u32 offset
  | _ => throw "an INDEX with offsets of a size other than 1 to 4"

/-- The INDEX at an offset, and the offset after it. The number of objects has 2 bytes in CFF and 4 in CFF2.
[`cff2#index-data/1,5,10,11,15,17-20`, `cff2#organization-of-the-cff2-table/6,7`, `cff2#subroutines/15,18`, `cff2/INDEX table/2`] -/
def read (cff2 : Bool) (b : Bytes) (offset : Nat) : Read (Index × Nat) := do
  let (count, offset) ← if cff2 then pure (← b.u32 offset, offset + 4) else pure (← b.u16 offset, offset + 2)
  if count = 0 then return (empty, offset)
  let offsetSize ← b.u8 offset
  let offsets := offset + 1
  let base := offsets + offsetSize * (count + 1) - 1
  let last ← readOffset b offsetSize (offsets + offsetSize * count)
  return ({ bytes := b, count, offsetSize, offsets, base }, base + last)

/-- What is asked of a reader of an INDEX in `CFF `: a font has no more subroutines than Appendix B of #5177 allows. -/
def KeepsTheLimit (read : Bytes → Nat → Read (Index × Nat)) : Prop :=
  ∀ b offset i next, read b offset = .ok (i, next) → i.count ≤ Limit.subroutines

/-- spec 064 FR2: nothing has to refuse an INDEX with too many subroutines, for it says its count in 16 bits. -/
theorem read_keepsTheLimit : KeepsTheLimit (read false) := by
  intro b offset i next h
  have small : ∀ n, b.u16 offset = .ok n → n < 0x10000 := by
    intro n h
    unfold Bytes.u16 at h
    split at h
    · cases h
      have := (b.get offset (by omega)).toNat_lt
      have := (b.get (offset + 1) (by omega)).toNat_lt
      omega
    · cases h
  unfold read at h
  cases hc : b.u16 offset with
  | error e => simp [hc, bind, Except.bind] at h
  | ok count =>
    have := small count hc
    simp only [Bool.false_eq_true, ↓reduceIte, hc, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h; exact Nat.zero_le _
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact Nat.le_trans (Nat.le_of_lt this) (by decide)

/-- spec 064 FR2: `read_keepsTheLimit` refuses a count that is read from other bytes too, as that of `CFF2` is, which has four (spec 005
FR13). -/
theorem count_of_more_bytes_is_wrong : ¬ KeepsTheLimit fun b offset => do
    let (i, next) ← read false b offset
    return ({ i with count := i.count * 0x10000 + 1 }, next) := by
  intro h
  exact absurd (h (.ofFile ⟨#[0, 1, 1, 1, 1]⟩) 0 _ _ rfl) (by decide +kernel)

/-- One object.
[`cff2#charstringindex/10`, `cff2#index-data/2-4,9,12-14,16`, `cff2#organization-of-the-cff2-table/17`] -/
def get (i : Index) (k : Nat) : Read Bytes := do
  if k ≥ i.count then throw "an INDEX has no such object"
  let first ← readOffset i.bytes i.offsetSize (i.offsets + i.offsetSize * k)
  let last ← readOffset i.bytes i.offsetSize (i.offsets + i.offsetSize * (k + 1))
  if first = 0 ∨ last < first then throw "the offsets of an INDEX are not in order"
  i.bytes.sub (i.base + first) (last - first)

end Index

/-! ## DICT -/

/-- A DICT: each operator, with 0x0C00 added to the second byte of one that has two, and the numbers before it. -/
abbrev Dict := List (Nat × Array Rat)

namespace Dict

/-- `n × 10^e` -/
def decimal (n e : Int) : Rat :=
  if e ≥ 0 then (n * 10 ^ e.toNat : Int) else mkRat n (10 ^ (-e).toNat)

/-- The number that nibbles spell in decimal (§4, Table 5; CFF2, "Binary coded decimal"): `10` is the point, `11` an E,
`12` an E with a minus after it, and `14` a minus. CFF2 has a regular expression for what is one,
`-?([1-9][0-9]*|0)?(\.[0-9]*)?(E-?[1-9][0-9]*)?`, and examples: nothing and `.` are 0, `05` and `E05` are invalid, and so
is `E5`, although the expression takes it. #5176 has none of this.
[`cff2#binary-coded-decimal/2,3,10-14,19,20,22`] -/
def decimalOf (cff2 : Bool) (nibbles : List Nat) (mostBits : Nat := mostBits) : Read Rat := do
  -- CFF2 leaves open how exact such a number is
  if nibbles.length > mostBits then tooLong
  let digits (l : List Nat) : List Nat × List Nat := (l.takeWhile (· < 10), l.dropWhile (· < 10))
  let number (l : List Nat) : Int := (l.foldl (fun n d => 10 * n + d) 0 : Nat)
  let (isNegative, unsigned) := match nibbles with
    | 14 :: rest => (true, rest)
    | _ => (false, nibbles)
  let (whole, rest) := digits unsigned
  let (fraction, exponent) := match rest with
    | 10 :: rest => digits rest
    | _ => ([], rest)
  let sized (l : List Nat) : Bool := l.head? ≠ some 0 ∨ !cff2
  unless sized whole ∨ whole = [0] do throw "a real number with a 0 before it"
  if cff2 ∧ rest = exponent ∧ whole.isEmpty ∧ !exponent.isEmpty then throw "an exponent without a number"
  let exponent ← match exponent with
    | [] => pure 0
    | sign :: e =>
      unless (sign = 11 ∨ sign = 12) ∧ !e.isEmpty ∧ e.all (· < 10) ∧ sized e do throw "a real number that is none"
      pure (if sign = 12 then -number e else number e)
  if exponent.natAbs > mostBits then tooLong
  let value ← bounded mostBits (decimal (number (whole ++ fraction)) (exponent - fraction.length))
  return if isNegative then -value else value

/-- A real number, from the byte after its first one, and the offset after it. One or two halves of a byte that are 15 end it, so that it
takes whole bytes (§4).
[`cff2#binary-coded-decimal/1,4-9`, `cff2#encoded-number-formats/13`, `cff2#organization-of-the-cff2-table/35`, `cff2#privatedict/19,20`, `cff2#topdict-operator-specifications/20`] -/
def readReal (cff2 : Bool) (b : Bytes) (offset : Nat) (mostBits : Nat := mostBits) : Read (Rat × Nat) := do
  let mut nibbles : List Nat := []
  let mut offset := offset
  let mut ended := false
  for _ in [offset:b.size] do
    if ended then break
    let byte ← b.u8 offset
    offset := offset + 1
    if byte = 0xFF then ended := true
    else if byte / 16 = 15 then throw "a real number that goes on after its end"
    else
      nibbles := byte / 16 :: nibbles
      if byte % 16 = 15 then ended := true else nibbles := byte % 16 :: nibbles
  unless ended do throw "a real number without an end"
  return (← decimalOf cff2 nibbles.reverse mostBits, offset)

/-- The operators of a DICT and their numbers (§4). `blend` is what the CFF2 operator of that name does to the numbers
before it; `none` where there is none.
[`cff2#dict-data/1,3-5,7-15,17,18`, `cff2#organization-of-the-cff2-table/4,5`, `cff2#stack-based-cff2-decoding/14-16`] -/
def read (cff2 : Bool) (b : Bytes) (blend : Option (Array Rat → Read (Array Rat)) := none)
    (mostBits : Nat := mostBits) : Read Dict := do
  let mut dict : Dict := []
  let mut operands : Array Rat := #[]
  let mut offset := 0
  for _ in [0:b.size] do
    -- at most 48 numbers before an operator (§4); CFF2 has 513
    if operands.size > (if cff2 then 513 else 48) then throw "too many numbers before an operator"
    if offset ≥ b.size then break
    let b0 ← b.u8 offset
    if b0 = 30 then
      let (x, next) ← readReal cff2 b (offset + 1) mostBits
      operands := operands.push x
      offset := next
    else if b0 = 28 then
      operands := operands.push (← b.i16 (offset + 1))
      offset := offset + 3
    else if b0 = 29 then
      operands := operands.push (← b.i32 (offset + 1))
      offset := offset + 5
    else if 32 ≤ b0 ∧ b0 ≤ 246 then
      operands := operands.push ((b0 : Int) - 139)
      offset := offset + 1
    else if 247 ≤ b0 ∧ b0 ≤ 250 then
      operands := operands.push (((b0 : Int) - 247) * 256 + (← b.u8 (offset + 1)) + 108)
      offset := offset + 2
    else if 251 ≤ b0 ∧ b0 ≤ 254 then
      operands := operands.push (-((b0 : Int) - 251) * 256 - (← b.u8 (offset + 1)) - 108)
      offset := offset + 2
    else if b0 = 12 then
      dict := (0x0C00 + (← b.u8 (offset + 1)), operands) :: dict
      operands := #[]
      offset := offset + 2
    else if h : b0 = PrivateDict2.blend ∧ blend.isSome then
      operands ← blend.get h.2 operands
      offset := offset + 1
    -- 22 to 27 and 31 are reserved; in CFF2 what nobody knows is ignored
    else if b0 ≤ 27 ∨ b0 = 31 then
      dict := (b0, operands) :: dict
      operands := #[]
      offset := offset + 1
    else throw "a byte that is not in a DICT"
  unless operands.isEmpty do throw "numbers without an operator"
  if cff2 then dict := dict.filter (operators2.contains ·.1)
  -- a DICT has no key twice (`cff2#dict-data/6`)
  if cff2 ∧ (dict.length > operators2.length ∨ !decide (dict.map (·.1)).Nodup) then throw "an operator that is twice in a DICT"
  return dict.reverse

/-- The numbers of an operator. One that is there twice in `CFF ` counts the last time, as a key of a dictionary does;
what #5176 leaves open. -/
def get? (d : Dict) (operator : Nat) : Option (Array Rat) :=
  (d.reverse.find? (·.1 = operator)).map (·.2)

/-- The numbers of an operator that takes offsets, sizes or indexes, if it is there. -/
def naturals? (d : Dict) (operator : Nat) : Read (Option (List Nat)) :=
  match d.get? operator with
  | none => .ok none
  | some numbers => some <$> numbers.toList.mapM fun x =>
    if x.den = 1 ∧ x.num ≥ 0 then .ok x.num.toNat else throw "an operator of a DICT with a number that is not natural"

/-- The one natural number of an operator, if it is there. -/
def natural? (d : Dict) (operator : Nat) : Read (Option Nat) := do
  match ← d.naturals? operator with
  | none => return none
  | some [n] => return some n
  | some _ => throw "an operator of a DICT without one number"

/-- The numbers of an operator that takes a delta: each but the first is the difference from the one before it.
[`cff2#privatedict/15-17`, `cff2#privatedict-hinting-operators/4,29,41,62`] -/
def deltas (d : Dict) (operator : Nat) : Array Rat :=
  ((d.get? operator).getD #[]).foldl (init := (#[], (0 : Rat))) (fun (all, sum) x => (all.push (sum + x), sum + x)) |>.1

/-- The numbers of an operator, or its default in a table of these (§4). -/
def value (defaults : List (Nat × Array Rat)) (d : Dict) (operator : Nat) : Array Rat :=
  (d.get? operator <|> defaults.lookup operator).getD #[]

/-- The one number of an operator that takes one, or its default; `none` where it has neither. A boolean is a number that is 0 or 1 (§4, Table 6).
[`cff2#dict-data/19,20`] -/
def number? (defaults : List (Nat × Array Rat)) (d : Dict) (operator : Nat) : Read (Option Rat) :=
  match d.value defaults operator with
  | #[] => .ok none
  | #[x] => .ok (some x)
  | _ => throw "an operator of a DICT without one number"

end Dict

/-! ## Which Private DICT a glyph uses -/

/-- Which Font DICT each glyph is in, and with it which Private DICT and subroutines. -/
inductive FontSelect where
  /-- There is one for all. -/
  | one
  | each (fonts : Elems Nat)
  /-- The first glyph of each range, and its Font DICT. -/
  | ranges (count : Nat) (get : Nat → Read (Nat × Nat))
deriving Inhabited

namespace FontSelect

/-- Ranges, if they are what the text asks for: the first one begins with glyph 0, each after the one before it, and the
sentinel is the number of glyphs.
[`cff2#fontdictselect/13-16`] -/
def ofRanges (count sentinel numGlyphs : Nat) (get : Nat → Read (Nat × Nat)) : Read FontSelect := do
  if sentinel ≠ numGlyphs then throw "a sentinel that is not the number of glyphs"
  let firsts := (← (List.range count).mapM get).map (·.1) ++ [sentinel]
  unless firsts.head? = some 0 ∧ (firsts.zip firsts.tail).all fun (first, next) => first < next do
    throw "ranges of glyphs that are not in order"
  return .ranges count get

/-- FDSelect (§19), and FontDICTSelect of CFF2, which has the same formats and one more.
[`cff2#fontdictselect/5-7,10,12`] -/
def read (cff2 : Bool) (b : Bytes) (offset numGlyphs : Nat) : Read FontSelect := do
  match ← b.u8 offset with
  | 0 => return .each (← FontDICTSelectFormat0.read numGlyphs b offset).fontDICTIDs
  | 3 =>
    let t ← FontDICTSelectFormat3.read b offset
    ofRanges t.numRanges t.sentinel numGlyphs fun k => return (fun r => (r.first, r.fontDICTID)) (← t.ranges.get k)
  | 4 =>
    if !cff2 then throw "an unknown format of FDSelect"
    let t ← FontDICTSelectFormat4.read b offset
    ofRanges t.numRanges t.sentinel numGlyphs fun k => return (fun r => (r.first, r.fontDICTID)) (← t.ranges.get k)
  | _ => throw "an unknown format of FDSelect"

/-- The Font DICT of the last of `count` ranges, from `first` on, that starts at a glyph or before it. The range before
`first` starts there. -/
def search (range : Nat → Read (Nat × Nat)) (glyph : Nat) : (count first : Nat) → Read Nat
  | 0, first => return (← range (first - 1)).2
  | count + 1, first => do
    let half := (count + 1) / 2
    if (← range (first + half)).1 ≤ glyph then search range glyph (count - half) (first + half + 1)
    else search range glyph half first
termination_by count => count
decreasing_by all_goals omega

/-- The Font DICT of a glyph. -/
def get (s : FontSelect) (glyph : Nat) : Read Nat :=
  match s with
  | one => .ok 0
  | each fonts => fonts.get glyph
  -- the first range starts with glyph 0; without any there are no glyphs, and reading the first one is a fault
  | ranges count range => search range glyph count 0

end FontSelect

/-! ## The table -/

/-- A Font DICT with its Private DICT and its subroutines. -/
structure FontDict where
  dict : Dict
  privateDict : Dict
  subrs : Index
  /-- CFF2: which part of the store `blend` uses for its glyphs, unless their charstrings say another one. -/
  vsindex : Nat := 0
deriving Inhabited

/-- `CFF `, or `CFF2` at an instance.
[`cff2#charstringindex/1-3,5`, `cff2#overview-1/8`] -/
structure Table where
  bytes : Bytes
  cff2 : Bool
  top : Dict
  strings : Index
  globalSubrs : Index
  charStrings : Index
  /-- The Font DICTs of a font with CIDs, and of `CFF2`. In other fonts the Top DICT stands for the only one. -/
  dicts? : Option Index := none
  /-- Which of them a glyph is in. -/
  select : FontSelect
  /-- The regions that `blend` uses, in CFF2. -/
  variations? : Option ItemVariations := none
  /-- The coordinates that `blend` uses, in 1/16384. -/
  instance_ : Array Int := #[]
  /-- How long the numbers of its DICTs can be. -/
  mostBits : Nat := mostBits
  /-- Whose numbers its outlines have. -/
  rounding : Rounding := .exact
deriving Inhabited

/-! ## Variations -/

/-- The scalars of the regions that a part of the store has, at an instance. Of more than 512 regions one `blend` cannot have a delta
for each, whatever they count: the stack has 513 numbers. So the first 513 are enough to see that.
[`cff2#charstring-variation-operators/3,5`, `cff2#fvar-table/5`, `cff2#overview-2/16,17`, `cff2#privatedict-variation-operators/5-8`, `cff2#variation-operators/18-20`,
`cff2#variationstore/3,26-28`, `otvarcommonformats#item-variation-store/2`, `otvarcommonformats#overview/41,42`, `otvaroverview#variation-data-tables-and-miscellaneous-requirements/24,26`] -/
def scalars (variations? : Option ItemVariations) (instance_ : Array Int) (vsindex : Nat) (mostBits : Nat := mostBits) (rounding : Rounding := .exact) :
    Read (Array Rat) := do
  let some v := variations? | throw "a blend without variations"
  let regions ← v.regionsOf vsindex
  let scalars ← (List.range (min regions.count 513)).mapM fun k => do
    rounding.readScalar (← v.region (← regions.get k)).toList instance_.toList mostBits
  addable mostBits scalars.toArray

/-- What holds of everything that a reader gives holds of all that it gives for a list. -/
theorem forall_of_mapM {α β : Type} {f : α → Read β} {P : β → Prop} (hf : ∀ a b, f a = .ok b → P b) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → ∀ b ∈ r, P b := by
  intro l
  induction l with
  | nil => intro r h b hb; cases h; cases hb
  | cons a l ih =>
    intro r h b hb
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error e => rw [ha] at h; cases h
    | ok x =>
      rw [ha] at h
      cases hl : l.mapM f with
      | error e => rw [hl] at h; cases h
      | ok rest =>
        rw [hl] at h
        cases h
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hf a _ ha
        · exact ih rest hl b hb

/-- What is asked of the scalars of a part of the store: at the default no region counts. -/
def CountNothingAtDefault (scalars : Option ItemVariations → Array Int → Nat → Nat → Read (Array Rat)) : Prop :=
  ∀ v? c, c.toList.all (· = 0) = true → ∀ k most a, scalars v? c k most = .ok a → ∀ s ∈ a, s = 0

/-- spec 064 FR3: at the default no region of a part of the store counts, so `blend_default` is about every charstring there. -/
theorem scalars_default : CountNothingAtDefault fun v? c k most => scalars v? c k most := by
  intro v? c h k most a ha
  dsimp only at ha
  unfold scalars at ha
  cases v? with
  | none => cases ha
  | some v =>
    simp only at ha
    cases hr : v.regionsOf k with
    | error e => rw [hr] at ha; cases ha
    | ok regions =>
      rw [hr] at ha
      have ha : (do
        let scalars ← (List.range (min regions.count 513)).mapM fun k => do
          readScalar (← v.region (← regions.get k)).toList c.toList most
        addable most scalars.toArray : Read (Array Rat)) = .ok a := ha
      cases hm : ((List.range (min regions.count 513)).mapM fun k => do
          readScalar (← v.region (← regions.get k)).toList c.toList most : Read (List Rat)) with
      | error e => rw [hm] at ha; cases ha
      | ok r =>
        rw [hm] at ha
        have ha : addable most r.toArray = .ok a := ha
        have same : a = r.toArray := by
          unfold addable at ha
          dsimp only at ha
          split at ha
          all_goals first | (cases ha; rfl) | cases ha
        subst same
        intro s hs
        refine forall_of_mapM (P := (· = 0)) ?_ _ _ hm s (by simpa using hs)
        intro k s hk
        cases hg : regions.get k with
        | error e => rw [hg] at hk; cases hk
        | ok r =>
          rw [hg] at hk
          have hk : (do readScalar (← v.region r).toList c.toList most : Read Rat) = .ok s := hk
          cases hx : v.region r with
          | error e => rw [hx] at hk; cases hk
          | ok region => rw [hx] at hk; exact readScalar_default h hk

/-- What `blend` does with the numbers before it (`cff2#variation-operators`): they are `n` values, for each value its delta in each of
the `k` regions, and `n`. To each value come its deltas, each by the scalar of its region.
[`cff2#advanced-uses-of-blend/1-5,11,12`, `cff2#introduction/4`, `cff2#overview-2/7,8,11,13`, `cff2#privatedict/11`, `cff2#stack-based-cff2-decoding/17,18`,
`cff2#variation-operators/13,16,21-30,38-41,44,45,47,49-51`] -/
def blend (scalars : Array Rat) (stack : Array Rat) (rounding : Rounding := .exact) : Read (Array Rat) := do
  let some last := stack.back? | throw "blend without a number"
  let k := scalars.size
  unless last.den = 1 ∧ last.num ≥ 0 ∧ last.num.toNat * (k + 1) < stack.size do throw "blend without enough numbers"
  -- without regions the values are already there
  if k = 0 then return stack.pop
  let n := last.num.toNat
  let base := stack.size - 1 - n * (k + 1)
  let blended := (Array.range n).map fun i =>
    (List.range k).foldl (init := stack[base + i]!) fun v j => v + rounding.fixed (stack[base + n + i * k + j]! * scalars[j]!)
  return stack.shrink base ++ blended

/-- `blend`, whose results are not too long. What is below them on the stack is as it was, and without regions they are, too.
[`cff2#charstring-variation-operators/10-14`, `cff2#overview-2/2-5`, `cff2#privatedict-variation-operators/14-19`] -/
def blendWithin (most : Nat) (scalars stack : Array Rat) (rounding : Rounding := .exact) : Read (Array Rat) := do
  let n := if scalars.isEmpty then 0 else (stack.back?.map (·.num.toNat)).getD 0
  let result ← blend scalars stack rounding
  for k in [result.size - n:result.size] do let _ ← bounded most result[k]!
  return result

/-- What `blend` leaves when no region counts: the values without their deltas. -/
def IsPlainWithoutScalars (blend : Array Rat → Array Rat → Read (Array Rat)) : Prop :=
  ∀ scalars stack result, (∀ s ∈ scalars, s = 0) → blend scalars stack = .ok result →
    ∃ base n, base + n * (scalars.size + 1) + 1 = stack.size ∧ stack.back? = some (n : Rat) ∧
      result = stack.extract 0 base ++ (Array.range n).map fun i => stack[base + i]!

/-- spec 064 FR3: at the default instance, where every scalar is 0, `blend` leaves the default values, whosever numbers it has. -/
theorem blend_default (rounding : Rounding) : IsPlainWithoutScalars (blend · · rounding) := by
  have zero : rounding.fixed 0 = 0 := by cases rounding <;> decide +kernel
  intro scalars stack result h hb
  change blend scalars stack rounding = .ok result at hb
  unfold blend at hb
  cases hl : stack.back? with
  | none => rw [hl] at hb; cases hb
  | some last =>
    rw [hl] at hb
    dsimp only at hb
    split at hb
    next hn =>
      obtain ⟨hd, hp, hs⟩ := hn
      have hlast : last = (last.num.toNat : Rat) := by
        refine Rat.ext ?_ ?_
        · show last.num = _
          rw [Rat.num_natCast, Int.toNat_of_nonneg hp]
        · rw [hd, Rat.den_natCast]
      refine ⟨stack.size - 1 - last.num.toNat * (scalars.size + 1), last.num.toNat, by omega, congrArg some hlast, ?_⟩
      split at hb
      next hk =>
        cases hb
        rw [hk] at hs ⊢
        refine Array.ext (by simp; omega) fun i h1 _ => ?_
        have h1 : i < stack.size - 1 := by simpa using h1
        rw [Array.getElem_pop, Array.getElem_append]
        split
        · rw [Array.getElem_extract]
          simp
        next hi =>
          have hi : stack.size - 1 - last.num.toNat * (0 + 1) ≤ i := by simp at hi; omega
          simp only [Array.getElem_map, Array.getElem_range, Array.size_extract]
          rw [getElem!_pos stack _ (by omega)]
          congr 1
          omega
      next =>
        cases hb
        rw [Array.shrink_eq_take]
        congr 1
        refine Array.map_congr_left fun i _ => ?_
        have go : ∀ (l : List Nat) (v : Rat) (f : Nat → Rat), (∀ j ∈ l, j < scalars.size) →
            l.foldl (init := v) (fun v j => v + rounding.fixed (f j * scalars[j]!)) = v := by
          intro l
          induction l with
          | nil => intro v f _; rfl
          | cons j l ih =>
            intro v f hj
            have hj' := hj j List.mem_cons_self
            rw [List.foldl_cons, getElem!_pos scalars j hj', h _ (Array.getElem_mem hj'), Rat.mul_zero, zero, Rat.add_zero]
            exact ih v f fun k hk => hj k (List.mem_cons_of_mem _ hk)
        exact go _ _ _ fun j hj => List.mem_range.mp hj
    next => cases hb

/-- spec 064 FR3: `blend_default` refuses a `blend` that leaves the deltas in the place of the values (spec 005 FR13). -/
theorem swapped_blend_is_wrong : ¬ IsPlainWithoutScalars fun _ stack => return stack.extract 1 2 := by
  intro h
  obtain ⟨base, n, h1, h2, h3⟩ := h #[0] #[5, 7, 1] #[7] (by simp) rfl
  have hn : (n : Rat) = 1 := by simpa using h2.symm
  have hn : n = 1 := by exact_mod_cast hn
  subst hn
  have hb : base = 0 := by simpa using h1
  subst hb
  revert h3
  decide +kernel

/-! ## Matrices -/

/-- Where a FontMatrix takes the points of a charstring: `(x, y)` goes to `(a x + c y + tx, b x + d y + ty)`. -/
structure FontMatrix where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  tx : Rat
  ty : Rat
deriving Repr, DecidableEq, Inhabited

namespace FontMatrix

/-- The numbers of the operator FontMatrix (§9, Table 9; CFF2, "FontMatrix"). -/
def ofNumbers (numbers : Array Rat) (cff2 : Bool) : Read FontMatrix := do
  let #[a, b, c, d, tx, ty] := numbers | throw "a FontMatrix without six numbers"
  -- CFF2: both scales are the same, and all else is 0 (`cff2#topdict-operator-specifications/24`)
  if cff2 ∧ (a ≠ d ∨ b ≠ 0 ∨ c ≠ 0 ∨ tx ≠ 0 ∨ ty ≠ 0) then throw "a FontMatrix that does more than scale"
  return ⟨a, b, c, d, tx, ty⟩

def apply (m : FontMatrix) (x y : Rat) : Rat × Rat := (m.a * x + m.c * y + m.tx, m.b * x + m.d * y + m.ty)

/-- What `first` does, and then what `m` does. -/
def after (m first : FontMatrix) : FontMatrix where
  a := m.a * first.a + m.c * first.b
  b := m.b * first.a + m.d * first.b
  c := m.a * first.c + m.c * first.d
  d := m.b * first.c + m.d * first.d
  tx := m.a * first.tx + m.c * first.ty + m.tx
  ty := m.b * first.tx + m.d * first.ty + m.ty

/-- The same with `k` times as many units. -/
def times (m : FontMatrix) (k : Rat) : FontMatrix := ⟨k * m.a, k * m.b, k * m.c, k * m.d, k * m.tx, k * m.ty⟩

/-- What a unit of a charstring is of an em: the size of the last coefficient, which is the scale of a matrix that does
nothing else, or of another one if that is 0. -/
def scale? (m : FontMatrix) : Option Rat := ([m.d, m.b, m.a, m.c].find? (· ≠ 0)).map (·.abs)

/-- A matrix made of two does what the one does and then what the other does. -/
def IsComposition (after : FontMatrix → FontMatrix → FontMatrix) : Prop :=
  ∀ m first x y, (after m first).apply x y = m.apply (first.apply x y).1 (first.apply x y).2

/-- spec 064 FR2: matrices are put together as what they do is. -/
theorem apply_after : IsComposition after := by
  intro m first x y
  simp only [apply, after, Prod.mk.injEq]
  constructor <;> grind

/-- spec 064 FR2: `apply_after` refuses matrices that are put together in the other order (spec 005 FR13). -/
theorem before_is_wrong : ¬ IsComposition fun m first => first.after m :=
  fun h => absurd (h ⟨2, 0, 0, 2, 0, 0⟩ ⟨1, 0, 0, 1, 1, 0⟩ 0 0) (by decide +kernel)

end FontMatrix

namespace Table

/-- The Private DICT that a Top DICT or a Font DICT points to, with its subroutines, whose offset is from the start of
the Private DICT. `scalars` are those of `blend`, by `vsindex`.
[`cff2#privatedict/3,4,6,8-10`, `cff2#privatedict-subroutine-operator/3,4`, `cff2#privatedict-variation-operators/10`, `cff2#subroutines/19`, `cff2#variation-operators/1,7`] -/
def readFont (b : Bytes) (cff2 : Bool) (dict : Dict) (scalars : Nat → Read (Array Rat)) (mostBits : Nat := Fonts.mostBits) :
    Read FontDict := do
  -- "The Private operator" has a size and an offset. Without glyphs a font needs none; CFF2 requires it.
  let some place ← dict.naturals? TopDict.Private
    | if cff2 then throw "a Font DICT without a Private DICT" else return { dict, privateDict := [], subrs := .empty }
  let [size, offset] := place | throw "a Private DICT without a size and an offset"
  let bytes ← b.sub offset size
  -- the operators of a DICT are in any order, so `vsindex` is read before what is blended
  let unblended ← Dict.read cff2 bytes (if cff2 then some fun _ => .ok #[] else none) mostBits
  let vsindex ← if cff2 then unblended.natural? PrivateDict2.vsindex else pure none
  let vsindex := vsindex.getD 0
  -- computed once for all of the DICT, and only when there is a `blend`
  let scalars := Thunk.mk fun _ => scalars vsindex
  let blended (operands : Array Rat) : Read (Array Rat) := do blendWithin mostBits (← scalars.get) operands
  let privateDict ← Dict.read cff2 bytes (if cff2 then some blended else none) mostBits
  let subrs ← match ← privateDict.natural? PrivateDict.Subrs with
    | some o => (·.1) <$> Index.read cff2 b (offset + o)
    | none => pure .empty
  return { dict, privateDict, subrs, vsindex }

/-- How many bytes the header of the data has (§6). Its first one is the major version, which has to be known. The minor one says that there is something more, which a reader does
without, and the last one how many bytes offsets have, which the numbers of a DICT say themselves. -/
def headerSize (b : Bytes) : Read Nat := do
  if (← b.u8 0) = 1 then b.u8 2 else .error (.version "CFF")

end Table

/-- Fonts in one piece of data, with what they share (§2, Table 1): behind the header are their names, their Top DICTs, the strings and the global subroutines, one INDEX after the other. The
Top DICTs have the offsets of all the rest, from the start of the data on. -/
structure FontSet where
  bytes : Bytes
  names : Index
  tops : Index
  strings : Index
  globalSubrs : Index
  mostBits : Nat := mostBits
deriving Inhabited

namespace FontSet

/-- The set in some data. Each font has a name and a Top DICT with the same number (§8), and there is one at least (§7). -/
def read (b : Bytes) (mostBits : Nat := Fonts.mostBits) : Read FontSet := do
  let (names, offset) ← Index.read false b (← Table.headerSize b)
  let (tops, offset) ← Index.read false b offset
  if names.count = 0 ∨ tops.count ≠ names.count then throw "fonts without a name and a Top DICT for each"
  let (strings, offset) ← Index.read false b offset
  let (globalSubrs, _) ← Index.read false b offset
  return { bytes := b, names, tops, strings, globalSubrs, mostBits }

/-- The name of a font by its bytes, and `none` for one that was taken out of the set, which a 0 as the first byte says (§7). -/
def name? (s : FontSet) (k : Nat) : Read (Option (List Nat)) := do
  let b ← s.names.get k
  let name ← (List.range b.size).mapM b.u8
  return if name.head? = some 0 then none else some name

/-- The number of the font with this name. The names are in order (§7), so that a program can halve its way to one, past those that were taken out; here all are asked, which finds the same
one. -/
def find? (s : FontSet) (name : String) : Read (Option Nat) := do
  let wanted := name.toUTF8.data.toList.map (·.toNat)
  (List.range s.names.count).findM? fun k => return (← s.name? k) = some wanted

/-- What a Top DICT leads to. -/
def table (s : FontSet) (top : Dict) : Read Table := do
  let { bytes := b, strings, globalSubrs, mostBits, .. } := s
  let some offset ← top.natural? TopDict.CharStrings | throw "no CharStrings INDEX"
  let (charStrings, _) ← Index.read false b offset
  -- a CIDFont (§18) begins with ROS and has an array of Font DICTs
  if (top.get? TopDict.ROS).isSome then
    let some offset ← top.natural? TopDict.FDArray | throw "a CIDFont without an FDArray"
    let (dicts, _) ← Index.read false b offset
    let some offset ← top.natural? TopDict.FDSelect | throw "a CIDFont without an FDSelect"
    let select ← FontSelect.read false b offset charStrings.count
    return { bytes := b, cff2 := false, top, strings, globalSubrs, charStrings, dicts? := dicts, select, mostBits }
  else return { bytes := b, cff2 := false, top, strings, globalSubrs, charStrings, select := .one, mostBits }

/-- What the Top DICT of a synthetic font says for itself (§17). -/
def ofSynthetic : List Nat := [TopDict.FullName, TopDict.ItalicAngle, TopDict.FontMatrix, TopDict.Encoding]

/-- A font by its number (§8). A synthetic one (§17) is another font of the set, which is itself neither synthetic nor one with CIDs, with a few values of its own in the place of
those: a matrix that slants or widens it, or another encoding. -/
def font (s : FontSet) (k : Nat) : Read Table := do
  let top (k : Nat) : Read Dict := do Dict.read false (← s.tops.get k) none s.mostBits
  let own ← top k
  match ← own.natural? TopDict.SyntheticBase with
  | none => s.table own
  | some base =>
    let below ← top base
    if (below.get? TopDict.SyntheticBase).isSome ∨ (below.get? TopDict.ROS).isSome then
      throw "a synthetic font whose base is synthetic or has CIDs"
    s.table (below ++ own.filter fun (operator, _) => ofSynthetic.contains operator)

end FontSet

namespace Table

/-- The table `CFF `, which has one font (`cff#/9`): so none that is synthetic, for its base would have to be another one. -/
def read (b : Bytes) (mostBits : Nat := Fonts.mostBits) : Read Table := do
  let set ← FontSet.read b mostBits
  if set.names.count ≠ 1 then throw "a CFF table without one font"
  set.font 0

/-- The store of regions at an offset, behind its length (`cff2#variationstore`). Its parts say where they are, so that the length is not needed, and one that is not theirs changes nothing (`docs/open-points.md`).
[`cff2#variationstore/1`] -/
def readVariations (b : Bytes) (offset axisCount : Nat) : Read ItemVariations := do ItemVariations.read (← b.drop (offset + 2)) axisCount

/-- The table `CFF2` at an instance, whose coordinates are in 1/16384, of a font with so many axes.
[`cff#/14`, `cff2#fontdict/1-6`, `cff2#fontdictindex/1-4,7`, `cff2#fontdictselect/1,3,4`, `cff2#header/2-5`, `cff2#organization-of-the-cff2-table/10-15,23,24,26,31`, `cff2#subroutines/16`,
`cff2#topdict/1,3`, `cff2#topdict-operator-specifications/3-7,9-14`, `cff2#variationstore/2`, `glyphformatcomparison#other-cff2-versus-cff-differences/3-8`] -/
def read2 (b : Bytes) (instance_ : Array Int) (axisCount : Nat) (mostBits : Nat := Fonts.mostBits) : Read Table := do
  let header ← Cff2Header.read b
  let top ← Dict.read true (← b.sub header.headerSize header.topDICTSize) none mostBits
  let (globalSubrs, _) ← Index.read true b (header.headerSize + header.topDICTSize)
  let some offset ← top.natural? TopDict2.CharStringINDEXOffset | throw "no CharStringINDEX"
  let (charStrings, _) ← Index.read true b offset
  let some offset ← top.natural? TopDict2.FontDICTINDEXOffset | throw "no FontDICTINDEX"
  let (dicts, _) ← Index.read true b offset
  let select ← match ← top.natural? TopDict2.FontDICTSelectOffset with
    | some offset => FontSelect.read true b offset charStrings.count
    | none => if dicts.count = 1 then pure .one else throw "Font DICTs without a FontDICTSelect"
  let variations? ← match ← top.natural? TopDict2.VariationStoreOffset with
    | some offset => some <$> readVariations b offset axisCount
    | none => pure none
  return {
    bytes := b, cff2 := true, top, strings := .empty, globalSubrs, charStrings, dicts? := dicts, select, variations?, instance_, mostBits }

/-- A Font DICT by its number, with its Private DICT and subroutines.
[`cff2#overview/5,6`] -/
def fontDict (t : Table) (k : Nat) : Read FontDict := do
  let dict ← match t.dicts? with
    | none => pure t.top
    | some dicts =>
      if k ≥ dicts.count then throw "a glyph in a Font DICT that is not there"
      Dict.read t.cff2 (← dicts.get k) none t.mostBits
  readFont t.bytes t.cff2 dict (scalars t.variations? t.instance_ · t.mostBits) t.mostBits

/-- The Font DICT of a glyph. It is read for the glyph: what is wrong with another one does not matter to it. -/
def font (t : Table) (glyph : Nat) : Read FontDict := do t.fontDict (← t.select.get glyph)

/-- Whether the glyphs have CIDs in place of names (§18). -/
def isCid (t : Table) : Bool := (t.top.get? TopDict.ROS).isSome

/-- What takes the charstring of a glyph to units of the font; `none` when they are the same.

A FontMatrix goes from the units of charstrings to ems, and `unitsPerEm` of `head` says how many units an em has. Both
say the same of a font, and in CFF2 the two have to: so `unitsPerEm` is what counts of the scale of a matrix in
the Top DICT alone.

A Font DICT can have a matrix too, for its glyphs alone (§18 gives it a DICT of its own). With both, a point goes through the matrix of the
Font DICT and then through that of the Top DICT, as in PostScript (PostScript Language Reference, third edition, §5.11). So only what they do
together counts, and not which part of the scale is in which.
[`cff2#head-table/4,6`, `cff2#topdict-operator-specifications/16-19,21,22`] -/
def matrix? (t : Table) (unitsPerEm : Nat) (glyph : Nat) : Read (Option FontMatrix) := do
  let read (d : Dict) : Read (Option FontMatrix) := match d.get? TopDict.FontMatrix with
    | none => return none
    | some numbers => some <$> FontMatrix.ofNumbers numbers t.cff2
  let units : Rat := unitsPerEm
  match ← read t.top, ← if t.isCid then read (← t.font glyph).dict else pure none with
  | none, none => return none
  | none, some sub => return some (sub.times units)
  | some top, none => return some (top.times (match top.scale? with | some s => 1 / s | none => units))
  | some top, some sub => return some ((top.after sub).times units)

/-- The string of an SID (§10): one of the standard strings, or one of the String INDEX. -/
def string (t : Table) (sid : Nat) : Read String := do
  match standardStrings[sid]? with
  | some s => return s
  | none =>
    let b ← t.strings.get (sid - standardStrings.size)
    return String.ofList (b.toByteArray.data.toList.map fun c => Char.ofNat c.toNat)

/-- A charset of so many glyphs at an offset (§13), and the offset after it. Nothing says how many ranges there are: they go on until
every glyph has its SID. -/
def readCharset (b : Bytes) (numGlyphs offset : Nat) : Read (Array Nat × Nat) := do
  let format ← b.u8 offset
  if format = 0 then
    return (#[0] ++ (← (← Elems.of uint16 b (offset + 1) (numGlyphs - 1)).toArray), offset + 1 + 2 * (numGlyphs - 1))
  unless format = 1 ∨ format = 2 do throw "an unknown format of a charset"
  let mut sids := #[0]
  let mut offset := offset + 1
  for _ in [1:numGlyphs] do
    if sids.size ≥ numGlyphs then break
    let first ← b.u16 offset
    let left ← if format = 1 then b.u8 (offset + 2) else b.u16 (offset + 2)
    sids := sids ++ (Array.range (left + 1)).map (first + ·)
    offset := offset + if format = 1 then 3 else 4
  return (sids.extract 0 numGlyphs, offset)

/-- The SIDs of the glyphs in order, or the CIDs in a CIDFont (§13). Glyph 0 is `.notdef`, which no charset lists. A CIDFont has one of
its own. -/
def charset (t : Table) : Read (Array Nat) := do
  let numGlyphs := t.charStrings.count
  let predefined (charset : Array Nat) : Read (Array Nat) :=
    if t.isCid then throw "a CIDFont with a charset of names" else .ok (charset.extract 0 numGlyphs)
  match ← t.top.natural? TopDict.charset with
  | none | some 0 => predefined isoAdobeCharset
  | some 1 => predefined expertCharset
  | some 2 => predefined expertSubsetCharset
  | some offset => (·.1) <$> readCharset t.bytes numGlyphs offset

/-- An encoding at an offset (§12), and the offset after it: codes with the index of their glyph, in the order of the font. The first code
is that of glyph 1, in both formats, and the highest bit of the format says that more codes follow, each with the SID of its glyph. `sids`
are those of the glyphs. -/
def readEncoding (b : Bytes) (sids : Array Nat) (offset : Nat) : Read (Array (Nat × Nat) × Nat) := do
  let format ← b.u8 offset
  let count ← b.u8 (offset + 1)
  let mut offset := offset + 2
  let mut codes : Array Nat := #[]
  match format % 128 with
  | 0 =>
    codes ← (← Elems.of uint8 b offset count).toArray
    offset := offset + count
  | 1 =>
    for _ in [0:count] do
      let (first, left) := (← b.u8 offset, ← b.u8 (offset + 1))
      codes := codes ++ (Array.range (left + 1)).map (first + ·)
      offset := offset + 2
  | _ => throw "an unknown format of an encoding"
  let mut all := codes.mapIdx fun k code => (code, k + 1)
  if format ≥ 128 then
    let more ← b.u8 offset
    offset := offset + 1
    for _ in [0:more] do
      let (code, sid) := (← b.u8 offset, ← b.u16 (offset + 1))
      let some glyph := sids.findIdx? (· = sid) | throw "a code for a glyph that is not in the font"
      all := all.push (code, glyph)
      offset := offset + 3
  return (all, offset)

/-- The glyph of each of the 256 codes, 0 for those that have none (§12): A glyph that is not in the encoding has no code, and a CIDFont
has no encoding. Of two glyphs with one code the last one counts, which the text leaves open (`docs/open-points.md`), and what is beyond
the glyphs or beyond 255 is for nothing. A font in OpenType has its characters in `cmap`. -/
def encoding (t : Table) : Read (Array Nat) := do
  let none := Array.replicate 256 0
  if t.isCid then return none
  let sids ← t.charset
  let predefined (encoding : Array Nat) : Array Nat :=
    encoding.map fun sid => if sid = 0 then 0 else (sids.findIdx? (· = sid)).getD 0
  match ← t.top.natural? TopDict.Encoding with
  | .none | some 0 => return predefined standardEncoding
  | some 1 => return predefined expertEncoding
  | some offset =>
    let (all, _) ← readEncoding t.bytes sids offset
    return all.foldl (init := none) fun codes (code, glyph) =>
      if code < 256 ∧ glyph < sids.size then codes.set! code glyph else codes

/-- The glyph with a name (§11): the charset has an SID for each. A font with CIDs has no names. -/
def glyphNamed? (t : Table) (name : String) : Read (Option Nat) := do
  if t.isCid then return none
  return (← t.charset).findIdx? fun sid => (t.string sid).toOption = some name

/-- The glyph with a CID, which the charset of a CIDFont has in the place of names (§18). -/
def glyphOfCid? (t : Table) (cid : Nat) : Read (Option Nat) := do
  if t.isCid then return (← t.charset).findIdx? (· = cid) else return none

/-- What the CIDs of a font count: the registry, the ordering in it and the supplement, which ROS has together (§9, Table 10). -/
def collection? (t : Table) : Read (Option (String × String × Nat)) := do
  match ← t.top.naturals? TopDict.ROS with
  | none => return none
  | some [registry, ordering, supplement] => return some (← t.string registry, ← t.string ordering, supplement)
  | some _ => throw "an ROS without three numbers"

/-- The box around all glyphs of a font, each with its origin at one place: its left, lower, right and upper edge, in the units of charstrings (§9, FontBBox). Four zeros say
nothing ([PLRM] 5.2.1). -/
def box? (t : Table) : Read (Option (Rat × Rat × Rat × Rat)) :=
  match (t.top.value topDefaults TopDict.FontBBox).toList with
  | [0, 0, 0, 0] => .ok none
  | [left, bottom, right, top] => .ok (some (left, bottom, right, top))
  | _ => throw "a FontBBox without four numbers"

/-- How the outline of a glyph becomes something to see. -/
inductive Painting where
  /-- What is inside of it. -/
  | filled
  /-- A line along it, so wide in the units of the charstring. -/
  | stroked (width : Rat)
deriving Repr, DecidableEq, Inhabited

/-- How a glyph is painted: PaintType and StrokeWidth (§9, Table 9). The note has only their defaults, and PostScript's manual what they mean: 0 is filled, 2 is stroked, and other
numbers are not there ([PLRM] 5.2.1). A Font DICT can say it for its own glyphs. -/
def painting (t : Table) (glyph : Nat) : Read Painting := do
  if t.cff2 then return .filled
  -- the last one counts, so the Font DICT comes behind
  let own ← if t.isCid then pure (t.top ++ (← t.font glyph).dict) else pure t.top
  match ← own.number? topDefaults TopDict.PaintType with
  | some 0 => return .filled
  | some 2 => return .stroked ((← own.number? topDefaults TopDict.StrokeWidth).getD 0)
  | _ => throw "a PaintType other than 0 and 2"

end Table

end Cff

/-- The table `CFF ` of a font, or its table `CFF2` at an instance, if it has one. In both the number of charstrings is that of `maxp`
(`cff#/13`). Of both in one font it is `CFF2`, as engines take it; the standard does not say.
[`cff2#charstringindex/6`, `cff2#maxp-table/5`] -/
def Font.cff? (f : Font) (instance_ : Array Int := #[]) (mostBits : Nat := Fonts.mostBits) : Read (Option Cff.Table) := do
  let table ← match ← f.known? (.of "CFF2") Cff2Header.read with
    | some (b, _) => Cff.Table.read2 b instance_ (← f.axisCount) mostBits
    | none =>
      let some (b, _) ← f.known? (.of "CFF ") Cff.Table.headerSize | return none
      Cff.Table.read b mostBits
  unless table.charStrings.count = (← f.numGlyphs) do throw "CFF has another number of glyphs than maxp"
  return some table

end Fonts
