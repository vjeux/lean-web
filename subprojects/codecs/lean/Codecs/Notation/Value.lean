/-!
# Numbers and arrays, and what is not there

What the notation computes with: whole numbers of any size, and arrays of them, which begin at any place and grow when something is written. Everything
starts as `nothing`: a variable that was never written, a place of an array that nobody wrote, and a number that does not exist, such as a quotient by zero. What is
computed from nothing is nothing, but for zero times it, and a run ends where nothing is stored, asked or given back (spec 068 FR21).
-/

namespace Codecs.Notation

/-- What stands for nothing. It is a number that fits a word, so that arrays of numbers stay arrays of numbers and nothing is made for it, and so one number
less can be calculated: where that gives this one, the run ends as if nothing were there, with no answer and not with a wrong one. Its size is a prime,
which no product of others and no shift gives; AV1's warped prediction does calculate the round numbers beside it (§7.11.3.6). -/
def nothing : Int := -2147483629

/-- 1 for a condition that holds, 0 for one that does not. [H.264: 5.9/29, 30; VP9: 4.7/7/1, 2] -/
@[inline] def truth (b : Bool) : Int := if b then 1 else 0

/-! ## Calculations

Bits are those of numbers in two's complement, which go on to the left with their sign. -/

/-- `a & b` [H.264: 5.4/2 to 4; VP9: 4.4/1] -/
def andBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .ofNat a, .negSucc b => .ofNat (a - (a &&& b))
  | .negSucc a, .ofNat b => .ofNat (b - (b &&& a))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

/-- `a | b`: all but what neither of them has. [H.264: 5.4/5 to 7; VP9: 4.4/2] -/
def orBits (a b : Int) : Int := ~~~(andBits (~~~a) (~~~b))

/-- `a ^ b` [H.264: 5.4/8 to 10] -/
def xorBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

/-- `a << b`; nothing when `b` is below zero, or so large that no text means it. [H.264: 5.1/5, 6; 5.4/13, 14; VP9: 4.4/5/1 to 3] -/
def shiftLeft (a b : Int) : Int := match b with
  | .ofNat b => if b ≤ 4096 then a * ((1 <<< b : Nat) : Int) else nothing
  | .negSucc _ => nothing

/-- `a >> b`, which rounds down; nothing when `b` is below zero. [H.264: 5.4/11, 12; VP9: 4.4/4/1 to 3] -/
def shiftRight (a b : Int) : Int := match b with
  | .ofNat b => a >>> b
  | .negSucc _ => nothing

/-- `a / b`, cut towards zero; nothing when `b` is zero. [H.264: 5.1/7, 8; VP9: 4/1/1, 2; 4.1/4/1, 2] -/
def quotient (a b : Int) : Int := if b = 0 then nothing else a.tdiv b

/-- `a % b`, which the texts have for positive numbers alone; nothing for others. [H.264: 5.1/14, 15; VP9: 4.1/5] -/
def remainder (a b : Int) : Int := if a < 0 then nothing else if b ≤ 0 then nothing else a.tmod b

/-! ## Arrays -/

/-- An array: of numbers, or of arrays. The item that the text calls `i` is at `i + low`, and all others are `rest`. -/
inductive Arr where
  | empty
  | numbers (low : Nat) (items : Array Int) (rest : Int)
  | arrays (low : Nat) (items : Array Arr) (rest : Arr)
  /-- This number in all places, whatever levels it has. -/
  | every (value : Int)
deriving Inhabited, Repr

namespace Arr

/-- The number at `i`, or nothing. -/
@[inline] def number (a : @& Arr) (i : @& Int) : Int := match a with
  | .numbers low items rest => match i + low with
    | .ofNat i => if h : i < items.size then items[i] else rest
    | .negSucc _ => rest
  | .every value => value
  | _ => nothing

/-- The array at `i`, or an empty one. -/
@[inline] def array (a : @& Arr) (i : @& Int) : Arr := match a with
  | .arrays low items rest => match i + low with
    | .ofNat i => if h : i < items.size then items[i] else rest
    | .negSucc _ => rest
  | .every value => .every value
  | _ => .empty

/-- An array as one of numbers: the first item, the numbers that are there and those that are not. -/
@[inline] def allNumbers : Arr → Nat × Array Int × Int
  | .numbers low items rest => (low, items, rest)
  | .every value => (0, #[], value)
  | _ => (0, #[], nothing)

@[inline] def allArrays : Arr → Nat × Array Arr × Arr
  | .arrays low items rest => (low, items, rest)
  | .every value => (0, #[], .every value)
  | _ => (0, #[], .empty)

/-- The array with this number at `i`: it grows as far as that. -/
def putNumber (a : Arr) (i : Int) (value : Int) : Arr :=
  let (low, items, rest) := a.allNumbers
  match i + low with
  | .ofNat i =>
    if h : i < items.size then .numbers low (items.set i value) rest
    else .numbers low ((items ++ Array.replicate (i - items.size) rest).push value) rest
  | .negSucc more => .numbers (low + more + 1) (#[value] ++ Array.replicate more rest ++ items) rest

/-- The array with its item at `i` changed. The item is taken out while it is changed, so that no copy of it is made. -/
@[inline] def change (a : Arr) (i : Int) (f : Arr → Arr) : Arr :=
  let (low, items, rest) := a.allArrays
  match i + low with
  | .ofNat i =>
    if h : i < items.size then
      let own := items[i]
      let items := items.set i .empty
      .arrays low (items.set! i (f own)) rest
    else .arrays low ((items ++ Array.replicate (i - items.size) rest).push (f rest)) rest
  | .negSucc more => .arrays (low + more + 1) (#[f rest] ++ Array.replicate more rest ++ items) rest

mutual
/-- What `over` has in the places where it has something, and what `a` has in all others. -/
def merge (a over : Arr) : Arr := match over with
  | .numbers low items _ =>
    (items.foldl (fun (a, i) value => (if value = nothing then a else a.putNumber i value, i + 1)) (a, - (low : Int))).1
  | .arrays low ⟨items⟩ _ => mergeAll a (- (low : Int)) items
  | .every value => .every value
  | .empty => a
/-- The same for the items from `i` on. -/
def mergeAll (a : Arr) (i : Int) : List Arr → Arr
  | [] => a
  | .empty :: rest => mergeAll a (i + 1) rest
  | over :: rest => mergeAll (a.change i fun own => merge own over) (i + 1) rest
end

/-- How many items there are; nothing when nobody wrote one. -/
def length : Arr → Int
  | .numbers _ items _ => items.size
  | .arrays _ items _ => items.size
  | _ => nothing

mutual
/-- The array with zero in the last place of each array of numbers. -/
def withoutCounts : Arr → Arr
  | .numbers low items rest => .numbers low (if items.isEmpty then items else items.set! (items.size - 1) 0) rest
  | .arrays low ⟨items⟩ rest => .arrays low ⟨withoutAll items⟩ rest
  | other => other
def withoutAll : List Arr → List Arr
  | [] => []
  | a :: all => a.withoutCounts :: withoutAll all
end

/-- The number at a place of several levels, `a[ i ][ j ]`. -/
def numberAt (a : @& Arr) : (place : List Int) → Int
  | [] => nothing
  | [i] => a.number i
  | i :: place => (a.array i).numberAt place

/-- The array at a place. -/
def arrayAt (a : @& Arr) : (place : List Int) → Arr
  | [] => a
  | i :: place => (a.array i).arrayAt place

/-- The array with something else at a place. -/
def changeAt (a : Arr) (f : Arr → Arr) : (place : List Int) → Arr
  | [] => f a
  | i :: place => a.change i (·.changeAt f place)

/-- The array with a number at a place. -/
def putNumberAt (a : Arr) (value : Int) : (place : List Int) → Arr
  | [] => a
  | [i] => a.putNumber i value
  | i :: place => a.change i (·.putNumberAt value place)

end Arr

end Codecs.Notation
