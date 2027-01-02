import Heif.Gen.Avif
import Heif.Image
import Heif.Property

/-!
# Images by an expression (AVIF 4.2.3)

A `sato` item has a small program for a stack of whole numbers. It runs for each sample, with the samples of the input images at the same place, and what is left at its end is the sample of the image. What an
operator gives stays within the bits that the item names (4.2.3.3). Samples have to fit into these bits, too, but nothing says what a reader does with one that doesn't: it counts as it is, as in Chromium (`docs/open-points.md`).
-/

namespace Heif.Transform

open Raster Raster.Sdl Heif.Gen.Avif

/-- Operators with one operand (Table 2, 64 to 67). -/
inductive Unary where
  | negation
  | absolute
  | not
  /-- The place of the highest bit that is set. -/
  | bsr
deriving Repr, DecidableEq, Inhabited

/-- Operators with two (Table 2, 128 to 137). -/
inductive Binary where
  | sum
  | difference
  | product
  | quotient
  | and
  | or
  | xor
  | pow
  | min
  | max
deriving Repr, DecidableEq, Inhabited

inductive Token where
  | constant (n : Int)
  /-- A sample of an input image, by its place among them, from 0. -/
  | sample (input : Nat)
  | unary (own : Unary)
  | binary (own : Binary)
deriving Repr, DecidableEq, Inhabited

/-- What a number says that is a token; none for those that are reserved. -/
def Token.of (n : Nat) (constant : Int) : Option Token := match n with
  | 0 => some (.constant constant)
  | 64 => some (.unary .negation)
  | 65 => some (.unary .absolute)
  | 66 => some (.unary .not)
  | 67 => some (.unary .bsr)
  | 128 => some (.binary .sum)
  | 129 => some (.binary .difference)
  | 130 => some (.binary .product)
  | 131 => some (.binary .quotient)
  | 132 => some (.binary .and)
  | 133 => some (.binary .or)
  | 134 => some (.binary .xor)
  | 135 => some (.binary .pow)
  | 136 => some (.binary .min)
  | 137 => some (.binary .max)
  | n => if n ≤ 32 then some (.sample (n - 1)) else none

/-- An expression, and the bits of the numbers on its stack, that of the sign among them: 8, 16, 32 or 64 (Table 1). -/
structure Program where
  bits : Nat
  tokens : List Token
deriving Repr, DecidableEq, Inhabited

/-- Why an item is not such an image. -/
inductive Wrong where
  /-- It has a version or a token that nobody here knows, and the item is passed over (4.2.3.3). -/
  | unknown
  /-- It is no expression, and the file no valid one (4.2.3.4). -/
  | invalid
deriving Repr, DecidableEq, Inhabited

/-- How many numbers are on the stack behind some tokens. None where an operator has too few, or a sample is of no input. -/
def height? (inputs : Nat) : List Token → (now : Nat) → Option Nat
  | [], now => some now
  | .constant _ :: more, now => height? inputs more (now + 1)
  | .sample i :: more, now => if i < inputs then height? inputs more (now + 1) else none
  | .unary _ :: more, now => if 1 ≤ now then height? inputs more now else none
  | .binary _ :: more, now => if 2 ≤ now then height? inputs more (now - 1) else none

/-- Whether an expression keeps to 4.2.3.4: it has a token, no operator lacks an operand, each sample is of an input, and one number is left. -/
def Program.isValid (own : Program) (inputs : Nat) : Bool := !own.tokens.isEmpty && height? inputs own.tokens 0 = some 1

/-- The body of an item for so many inputs. -/
def read (body : ByteArray) (inputs : Nat) : Except Wrong Program := do
  -- What stands behind the version may be another one's.
  if (body[0]?.getD 0).toNat / 64 != 0 && 0 < body.size then throw .unknown
  -- [sample-transform-syntax/data-1/1, 2]
  let some own := SampleTransform.read (.of classes) body 0 body.size | throw .invalid
  -- [sample-transform-syntax/data-1/2, 3, 5]
  let some tokens := (own.get SampleTransform.i).mapM fun one => Token.of (one.get SampleTransform.token) (one.get SampleTransform.constant) | throw .unknown
  -- [sample-transform-syntax/data-1/1]
  let program : Program := { bits := 8 * 2 ^ own.get SampleTransform.bit_depth, tokens }
  if program.isValid inputs then return program else throw .invalid

/-- What is beyond the numbers of these bits becomes the least or the greatest of them (4.2.3.3). -/
def clamp (bits : Nat) (n : Int) : Int := max (-(2 ^ (bits - 1) : Nat)) (min ((2 ^ (bits - 1) : Nat) - 1) n)

/-- A logical operator on the bits of two numbers in two's complement. There are 17 at least, so that a sample that is too large for the stack keeps its own. -/
def onBits (bits : Nat) (f : Nat → Nat → Nat) (a b : Int) : Int :=
  let whole : Nat := 2 ^ max bits 17
  let n := f (a % whole).toNat (b % whole).toNat
  if 2 * n < whole then n else (n : Int) - whole

def Unary.of (bits : Nat) (own : Unary) (a : Int) : Int := clamp bits <| match own with
  | negation => -a
  | absolute => a.natAbs
  | not => -a - 1
  | bsr => if a ≤ 0 then 0 else a.toNat.log2

/-- A power, truncated toward zero. No power is worked out beyond the bits that count: past them its size is not seen. -/
def power (bits : Nat) (a b : Int) : Int :=
  if a = 0 then 0
  else if b < 0 then (if a = 1 then 1 else if a = -1 then (if b % 2 = 0 then 1 else -1) else 0)
  else if a.natAbs = 1 then (if a = 1 || b % 2 = 0 then 1 else -1)
  -- 2 to the power of `bits` is beyond every number of so many bits; only the sign is left then.
  else if (bits : Int) < b then (if 0 < a || b % 2 = 0 then (2 ^ bits : Nat) else -(2 ^ bits : Nat))
  else a ^ b.toNat

def Binary.of (bits : Nat) (own : Binary) (a b : Int) : Int := clamp bits <| match own with
  | sum => a + b
  | difference => a - b
  | product => a * b
  | quotient => if b = 0 then a else a.tdiv b
  | and => onBits bits (· &&& ·) a b
  | or => onBits bits (· ||| ·) a b
  | xor => onBits bits (· ^^^ ·) a b
  | pow => power bits a b
  | min => if a ≤ b then a else b
  | max => if a ≤ b then b else a

-- From https://github.com/webmproject/CrabbyAvif/blob/c6cd4481e0da25645fdaa5cfa8c76ebfbd7c3b66/src/internal_utils/sampletransform.rs#L124-L299
/-- The stack behind some tokens, its top first. Of two operands the right one was put there last (4.2.3.1). -/
def run (bits : Nat) (sample : Nat → Int) : List Token → List Int → List Int
  | [], stack => stack
  | .constant n :: more, stack => run bits sample more (n :: stack)
  | .sample i :: more, stack => run bits sample more (sample i :: stack)
  -- [sample-transform-syntax/data-1/4, 7]
  | .unary own :: more, a :: stack => run bits sample more (own.of bits a :: stack)
  -- [sample-transform-syntax/data-1/6, 7]
  | .binary own :: more, b :: a :: stack => run bits sample more (own.of bits a b :: stack)
  | _, stack => stack

/-- What an expression gives for a place. [sample-transform-syntax/data-1/8] -/
def Program.at_ (own : Program) (sample : Nat → Int) : Int := (run own.bits sample own.tokens []).headD 0

/-- spec 066 FR5: the check before is enough: a valid expression has each operand where it needs it, and leaves as many numbers as `height?` says. -/
theorem length_run (bits inputs : Nat) (sample : Nat → Int) (tokens : List Token) (stack : List Int) (n : Nat) (h : height? inputs tokens stack.length = some n) :
    (run bits sample tokens stack).length = n := by
  induction tokens generalizing stack with
  | nil => simpa [height?, run] using h
  | cons token more ih =>
    match token, stack with
    | .constant k, stack => exact ih (k :: stack) (by simpa [height?] using h)
    | .sample i, stack =>
      simp only [height?] at h
      split at h
      · exact ih (sample i :: stack) (by simpa using h)
      · cases h
    | .unary own, [] => simp [height?] at h
    | .unary own, a :: stack => exact ih (own.of bits a :: stack) (by simpa [height?] using h)
    | .binary own, [] => simp [height?] at h
    | .binary own, [a] => simp [height?] at h
    | .binary own, b :: a :: stack => exact ih (own.of bits a b :: stack) (by simpa [height?] using h)

/-- spec 066 FR5: one number is left of a valid expression. -/
theorem Program.isValid_run {own : Program} {inputs : Nat} (h : own.isValid inputs = true) (sample : Nat → Int) : (run own.bits sample own.tokens []).length = 1 := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact length_run own.bits inputs sample own.tokens [] 1 h.2

/-- From where to where the samples of each plane go (4.2.3.1): all numbers of their bits, or where the colors don't use all of them from the least sample to the greatest that a color has there by its matrix (ITU-T H.273, 8.3). Each
sample grows or falls evenly with red, green and blue, so the two stand at colors with nothing or all of each. By that the three planes of matrix 0 end at 235, and chroma at 240. -/
def ranges (colors : Nclx) (bits : Nat) : List (Int × Int) :=
  let whole : Int × Int := (0, (2 ^ bits : Nat) - 1)
  let corners := [0, 1].flatMap fun r => [0, 1].flatMap fun g => [0, 1].filterMap fun b =>
    Luma.samples? colors.matrix (Luma.weights? colors.matrix (Primaries.ofCode? colors.primaries)) bits false r g b
  let least (of : Nat × Nat × Nat → Nat) : Int × Int := corners.foldl (init := (whole.2, 0)) fun (a, b) one => (min a (of one), max b (of one))
  if colors.isFull || Luma.colorBits colors.matrix bits < 8 then [whole, whole, whole]
  -- A matrix whose samples need the transfer function has the ends of all others with chroma (equations 30 to 32).
  else if corners.isEmpty then let step : Int := (2 ^ (bits - 8) : Nat); [(16 * step, 235 * step), (16 * step, 240 * step), (16 * step, 240 * step)]
  else [least (·.1), least (·.2.1), least (·.2.2)]

/-- The image that an expression gives from some images of one size and format: each sample from those of the same channel at the same place, kept within the bits that `pixi` names and within a range for each plane (4.2.3.1). `channels` is how
many the item says that it has itself. None if that is another number than its inputs have, or if these differ in their sizes or formats. `computesAlpha` is whether the expression runs on the transparency of the inputs, too, where all have one: the text
says it of the channels of an image, and the transparency is another image (ISO/IEC 23008-12, 6.4.5). -/
def Program.image? (own : Program) (bitDepth : Nat) (ranges : List (Int × Int)) (channels : Nat) (computesAlpha : Bool) (inputs : Array Image) : Option Image := do
  let first ← inputs[0]?
  guard (first.planes.size = channels)
  guard (inputs.all fun one => one.width = first.width && one.height = first.height && one.planes.size = first.planes.size && one.subX = first.subX && one.subY = first.subY)
  let plane (p : Codecs.Plane) (own : Program) (range : Int × Int) (sample : Nat → Nat → Nat → Int) : Codecs.Plane :=
    Image.plane p.width p.height fun x y => (max range.1 (min range.2 (own.at_ fun i => sample i x y))).toNat.toUInt16
  let hasAlpha := computesAlpha && inputs.all (·.alpha?.isSome)
  return { first with
    bitDepth
    planes := first.planes.mapIdx fun k p => plane p own (ranges.getD k (0, 0)) fun i x y => ((inputs.getD i default).planes.getD k default).sample x y |>.toNat
    alpha? := if hasAlpha then first.alpha?.map fun (_, p) =>
        (bitDepth, plane p own (0, (2 ^ bitDepth : Nat) - 1) fun i x y => ((inputs.getD i default).alpha x y).toNat)
      else none }

end Heif.Transform
