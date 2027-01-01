import Compression.Reader
import Raster.Real.Format

/-!
# Reading a codestream of JPEG XL (ISO/IEC 18181-1, annex B)

A reader goes through the bits of a section, and stands beside the state of the entropy decoder (annex C), which goes on from one number to the next.
-/

namespace JpegXl

/-- Why a codestream isn't decoded further. -/
inductive Stop where
  /-- Its bytes end before it does. -/
  | short
  /-- It breaks what this clause says. -/
  | wrong (clause : String)
  /-- It asks for more than is allowed. -/
  | limit (what : String)
  /-- It has something that nobody may pass over who doesn't know it, as nobody here does (Table D.9). -/
  | unclear
deriving Repr, DecidableEq, Inhabited

/-- The bounds of a level (annex M, Table M.1). Those that are the same for both levels stand where they are looked at. -/
structure Level where
  /-- How many samples a channel has at most, and how many there are across or down. -/
  area : Nat
  side : Nat
  /-- Bytes of a profile. -/
  icc : Nat
  bits : Nat
  /-- How many extra channels there are, and whether one can be of black ink. -/
  extra : Nat
  hasBlack : Bool
  /-- Whether all numbers on the way fit into 16 bits. -/
  isNarrow : Bool
  /-- How many samples the splines of a frame can change: so many for each of the frame, so many more, and never more than this. -/
  reach : Nat × Nat × Nat
  /-- Of a modular image: its transforms, the channels that they make, and how deep a tree is. -/
  transforms : Nat
  channels : Nat
  depth : Nat
  /-- How many samples there are in frames that follow each other without time. -/
  still? : Option Nat
  /-- The shortest time that a frame is shown, in seconds. -/
  shortest : Rat
deriving Repr, DecidableEq, Inhabited

/-- Level 5, for pictures that are looked at. -/
def Level.five : Level :=
  { area := 2 ^ 28, side := 2 ^ 18, icc := 2 ^ 22, bits := 16, extra := 4, hasBlack := false, isNarrow := true, reach := (8, 2 ^ 25, 2 ^ 30), transforms := 8, channels := 256, depth := 64
    still? := some (2 ^ 28), shortest := 1 / 120 }

/-- Level 10, for work on pictures. -/
def Level.ten : Level :=
  { area := 2 ^ 40, side := 2 ^ 30, icc := 2 ^ 28, bits := 32, extra := 256, hasBlack := true, isNarrow := false, reach := (1024, 2 ^ 32, 2 ^ 42), transforms := 512, channels := 2 ^ 16, depth := 2048
    still? := none, shortest := 0 }

/-- The bounds for the number that a file has in its box (part 2, 9.3). -/
def Level.of? : Nat → Option Level
  | 5 => some .five
  | 10 => some .ten
  | _ => none

/-- What a reader goes through: the bits before `limit`, and the level that they keep to. `isBrowser` is for what the decoders of browsers do otherwise than the text, `jxl-rs` and `libjxl` (`docs/disagreements.md`), by their sources (`spec-data/jxl-rs/0.8.0/LICENSE.md`, `spec-data/libjxl/0.13.0/LICENSE.md`). -/
structure Input where
  data : ByteArray
  limit : Nat
  level : Level := .ten
  isBrowser : Bool := false

/-- Where a reader is, and what the entropy decoder keeps from one number to the next (C.1). -/
structure State where
  /-- The place of the next bit. -/
  pos : Nat
  /-- The state of the ANS decoder. -/
  ans : UInt32 := 0
  /-- The numbers that were decoded last, up to 2²⁰ of them, which LZ77 copies from. -/
  window : Array Nat := #[]
  /-- How many numbers are still to be copied, the place that the next of them comes from, and how many numbers there were. -/
  toCopy : Nat := 0
  copyAt : Nat := 0
  count : Nat := 0

abbrev M := ReaderT Input (EStateM Stop State)

/-- What comes out of a reader that begins at a bit and may go to another, and the place where it stops. -/
def M.on {α : Type} (m : M α) (data : ByteArray) (pos : Nat) (limit : Nat := 8 * data.size) (level : Level := .ten) (isBrowser : Bool := false) : Except Stop (α × Nat) :=
  match (m.run { data, limit, level, isBrowser }).run { pos } with
  | .ok a s => .ok (a, s.pos)
  | .error e _ => .error e

def wrong {α : Type} (clause : String) : M α := throw (.wrong clause)

/-- What must hold by a clause. -/
@[inline] def must (clause : String) (holds : Bool) : M Unit := if holds then pure () else wrong clause

/-- What the level allows (annex M). -/
@[inline] def within_ (holds : Level → Bool) : M Unit := do must "M" (holds (← read).level)

/-- A reader of another format, which stands in these bits. -/
@[inline] def within {ε α : Type} (clause : String) (r : Compression.Reader ε α) : M α := do
  let own ← read
  let s ← get
  match r own.data s.pos with
  | .ok a pos => if pos ≤ own.limit then set { s with pos }; pure a else throw .short
  | .needsInput => throw .short
  | .error _ => wrong clause

/-- `count` bytes from the place `i` on as a number, the first one lowest, on top of `sum`. -/
def bytesUp (data : ByteArray) (i : Nat) (shift sum : UInt64) : (count : Nat) → UInt64
  | 0 => sum
  | count + 1 =>
    let b : UInt64 := if h : i < data.size then data[i].toUInt64 else 0
    bytesUp data (i + 1) (shift + 8) (sum ||| (b <<< shift)) count

/-- The number in up to 56 bits (B.2.1). -/
@[inline] def u (n : Nat) : M Nat := do
  if n = 0 then return 0
  let own ← read
  let s ← get
  if own.limit < s.pos + n then throw .short
  let all := bytesUp own.data (s.pos / 8) 0 0 ((s.pos % 8 + n + 7) / 8)
  set { s with pos := s.pos + n }
  return ((all >>> (s.pos % 8).toUInt64) &&& ((1 <<< n.toUInt64) - 1)).toNat

/-- B.2.5 -/
@[inline] def bool : M Bool := return (← u 1) = 1

/-- One of the four ways that a `U32` can be written in: a number that is known, or some bits that are added to one (B.2.2). -/
inductive Way where
  | value (n : Nat)
  | bits (n : Nat) (from_ : Nat := 0)

/-- B.2.2 -/
def u32 (a b c d : Way) : M Nat := do
  match (match ← u 2 with | 0 => a | 1 => b | 2 => c | _ => d) with
  | .value n => return n
  | .bits n from_ => return (from_ + (← u n)) % 2 ^ 32

/-- What follows the first 12 bits of a long `U64`: 8 bits at a time, and 4 at the last. -/
def u64More : (fuel value shift : Nat) → M Nat
  | 0, value, _ => return value
  | fuel + 1, value, shift => do
    if ← bool then
      if shift = 60 then return value + (← u 4) <<< shift
      u64More fuel (value + (← u 8) <<< shift) (shift + 8)
    else return value

/-- B.2.3 -/
def u64 : M Nat := do
  match ← u 2 with
  | 0 => return 0
  | 1 => return 1 + (← u 4)
  | 2 => return 17 + (← u 8)
  | _ => u64More 7 (← u 12) 12

/-- The number that 16 bits are by IEEE 754 (4.2). -/
def binary16 (n : Nat) : Float :=
  let exponent : Nat := n / 2 ^ 10 % 2 ^ 5
  let mantissa := n % 2 ^ 10
  let size := if exponent = 0 then Float.scaleB (Float.ofNat mantissa) (-24) else Float.scaleB (Float.ofNat (2 ^ 10 + mantissa)) (Int.ofNat exponent - 25)
  if n / 2 ^ 15 % 2 = 1 then -size else size

/-- B.2.4 -/
def f16 : M Float := do
  let n ← u 16
  must "B.2.4" (n / 2 ^ 10 % 2 ^ 5 ≠ 31)
  return binary16 n

/-- The number of a value that has a name (B.2.6). -/
def enum (values : List Nat) (clause : String) : M Nat := do
  let v ← u32 (.value 0) (.value 1) (.bits 4 2) (.bits 6 18)
  must clause (values.contains v)
  return v

/-- B.2.7 -/
def toByte : M Unit := do
  let place := (← get).pos
  let n ← u ((8 - place % 8) % 8)
  must "B.2.7" (n = 0)

/-- `UnpackSigned` (4.2) -/
@[inline] def signed (n : Nat) : Int := if n % 2 = 0 then Int.ofNat (n / 2) else -Int.ofNat ((n + 1) / 2)

/-- ⌈log₂ n⌉ for a number that isn't 0. -/
def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- A quotient that is rounded up. -/
def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

/-- As many times what one reader reads. -/
def many {α : Type} (count : Nat) (one : M α) : M (Array α) := do
  let mut all := #[]
  for _ in [0:count] do all := all.push (← one)
  return all

/-- Goes over bits, whatever they are. -/
def skip (n : Nat) : M Unit := do
  let own ← read
  let s ← get
  if own.limit < s.pos + n then throw .short
  set { s with pos := s.pos + n }

/-- The bits of extensions, which are read over, since there are none that have a meaning (B.3, N). -/
def extensions : M Unit := do
  let there ← u64
  let sizes ← many ((List.range 64).filter there.testBit).length u64
  skip (sizes.foldl (· + ·) 0)

/-- A name of so many bytes. -/
def readName (clause : String) (bytes : Nat) : M String := do
  let all ← many bytes (u 8)
  match String.fromUTF8? ⟨all.map (·.toUInt8)⟩ with
  | some s => return s
  | none => wrong clause

end JpegXl
