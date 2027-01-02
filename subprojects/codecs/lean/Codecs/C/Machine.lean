/-!
# What a program in C runs on

`codecs-c` makes functions of Lean of those of a program in C (spec 068 FR8, DEC-7). They run here: on one row of bytes, in which an address is a number,
and which every function gets and gives back. A `short` has two of these bytes and an `int` four, the lowest first.

What C leaves open is an end with a name, where it could be seen: reading or writing where there is no memory, a quotient by zero, and a function that ends
without the value that it should have. A sum of `int`s that is too large goes round, as on every machine that programs of this kind run on.
-/

namespace Codecs.C

/-- Why a program does not go on. -/
inductive Stop where
  /-- It reads or writes at an address where there is nothing. -/
  | outside (address : UInt32)
  /-- `longjmp`: the program itself gives up what it was doing. -/
  | jump
  /-- An `assert` that does not hold. -/
  | notMeant
  | byZero
  | noValue
  /-- A loop that has run 2³² times. -/
  | endless
  /-- More calls of a function inside of each other than there is memory for. -/
  | tooDeep
deriving Repr, DecidableEq

/-- What a function does: with the memory as it is, to a value and the memory after it. -/
abbrev M := EStateM Stop ByteArray

/-! ## Reading and writing -/

/-- The address of the first byte. Before it is nothing: 0 is the address of nothing in C, and what is a little behind that is a part of nothing. -/
def first : UInt32 := 0x10000

/-- Which byte of the memory an address is. One before the first becomes a number that is larger than any memory. -/
@[inline] def place (at_ : UInt32) : Nat := (at_ - first).toNat

/-- The byte at an address, as an `int`. -/
@[inline] def u8 (at_ : UInt32) : M Int32 := fun m =>
  if h : place at_ < m.size then .ok m[place at_].toUInt32.toInt32 m else .error (.outside at_) m

/-- A `signed char`. -/
@[inline] def s8 (at_ : UInt32) : M Int32 := fun m =>
  if h : place at_ < m.size then .ok m[place at_].toInt8.toInt32 m else .error (.outside at_) m

/-- An `unsigned short`. -/
@[inline] def u16 (at_ : UInt32) : M Int32 := fun m =>
  if h : place at_ + 1 < m.size then .ok (m[place at_].toUInt32 ||| m[place at_ + 1].toUInt32 <<< 8).toInt32 m else .error (.outside at_) m

/-- A `short`. -/
@[inline] def s16 (at_ : UInt32) : M Int32 := fun m =>
  if h : place at_ + 1 < m.size then .ok (m[place at_].toUInt16 ||| m[place at_ + 1].toUInt16 <<< 8).toInt16.toInt32 m else .error (.outside at_) m

/-- An `unsigned int`, or an address. -/
@[inline] def u32 (at_ : UInt32) : M UInt32 := fun m =>
  if h : place at_ + 3 < m.size then
    .ok (m[place at_].toUInt32 ||| m[place at_ + 1].toUInt32 <<< 8 ||| m[place at_ + 2].toUInt32 <<< 16 ||| m[place at_ + 3].toUInt32 <<< 24) m
  else .error (.outside at_) m

/-- An `int`. -/
@[inline] def s32 (at_ : UInt32) : M Int32 := return (← u32 at_).toInt32

/-- An `unsigned long long`, whose lower half comes first. -/
@[inline] def u64 (at_ : UInt32) : M UInt64 := return (← u32 at_).toUInt64 ||| (← u32 (at_ + 4)).toUInt64 <<< 32

/-- A `long long`. -/
@[inline] def s64 (at_ : UInt32) : M Int64 := return (← u64 at_).toInt64

/-- Writes the lowest byte of a number. -/
@[inline] def put8 (at_ value : UInt32) : M Unit := fun m =>
  if h : place at_ < m.size then .ok () (m.set (place at_) value.toUInt8 h) else .error (.outside at_) m

/-- Writes the two lowest bytes of a number. -/
@[inline] def put16 (at_ value : UInt32) : M Unit := do
  put8 (at_ + 1) (value >>> 8)
  put8 at_ value

@[inline] def put32 (at_ value : UInt32) : M Unit := do
  put8 (at_ + 3) (value >>> 24)
  put8 (at_ + 2) (value >>> 16)
  put8 (at_ + 1) (value >>> 8)
  put8 at_ value

@[inline] def put64 (at_ : UInt32) (value : UInt64) : M Unit := do
  put32 (at_ + 4) (value >>> 32).toUInt32
  put32 at_ value.toUInt32

/-- `memset` -/
def fill (to : UInt32) (value : Int32) (size : UInt32) : M Unit := go size.toNat to
where
  go : (more : Nat) → UInt32 → M Unit
    | 0, _ => pure ()
    | more + 1, to => do put8 to value.toUInt32; go more (to + 1)

/-- `memcpy`, and what `=` does with a record. -/
def copy (to «from» size : UInt32) : M Unit := go size.toNat to «from»
where
  go : (more : Nat) → (to «from» : UInt32) → M Unit
    | 0, _, _ => pure ()
    | more + 1, to, «from» => do put8 to (← u8 «from»).toUInt32; go more (to + 1) («from» + 1)

/-- `memmove`: like `memcpy`, also where the one is a part of the other. So it begins at the end that the other one does not reach. -/
def move (to «from» size : UInt32) : M Unit := if to ≤ «from» then copy to «from» size else back size.toNat
where
  back : Nat → M Unit
    | 0 => pure ()
    | more + 1 => do put8 (to + more.toUInt32) (← u8 («from» + more.toUInt32)).toUInt32; back more

/-! ## New memory -/

/-- So many bytes of 0. -/
def zeros (size : Nat) : ByteArray := go size (size.log2 + 1) (ByteArray.empty.push 0) .empty
where
  /-- `part` has 1, 2, 4 and so on of them, those that the digits of `more` stand for. -/
  go : (more fuel : Nat) → (part out : ByteArray) → ByteArray
    | _, 0, _, out => out
    | more, fuel + 1, part, out => go (more / 2) fuel (part ++ part) (if more % 2 = 1 then out ++ part else out)

/-- `calloc`, `malloc` and `memalign`: memory behind all that is there, at a multiple of 16. It is 0, and nobody gives it back. An address of 0 says that there is
none. -/
def alloc (size : UInt32) : M UInt32 := fun m =>
  let start := (m.size + 15) / 16 * 16
  if first.toNat + start + size.toNat < 2 ^ 32 then .ok (first + start.toUInt32) (m ++ zeros (start - m.size + size.toNat)) else .ok 0 m

/-- Rows of 64 bytes, each as one number whose lowest byte is the first: `size` bytes in all. -/
def rows (size : Nat) (all : List Nat) : ByteArray := (all.foldl (fun out row => go 64 row out) .empty).extract 0 size
where
  go : (more row : Nat) → (out : ByteArray) → ByteArray
    | 0, _, out => out
    | more + 1, row, out => go more (row / 256) (out.push row.toUInt8)

/-- Variables with addresses in them: at the first of two, the second. -/
def withPointers (all : List (UInt32 × UInt32)) (bytes : ByteArray) : ByteArray :=
  match (all.forM fun (at_, to) => put32 at_ to) bytes with
  | .ok _ bytes | .error _ bytes => bytes

/-! ## Numbers and tests -/

/-- `true` as C has it. -/
@[inline] def truth (is : Bool) : Int32 := if is then 1 else 0

/-- `abs` -/
@[inline] def absolute (x : Int32) : Int32 := if x < 0 then -x else x

/-- A number to divide by. -/
@[inline] def notZero {α : Type} [BEq α] [OfNat α 0] (by_ : α) : M α := if by_ == 0 then throw .byZero else pure by_

/-- `assert` -/
@[inline] def holds (is : Bool) : M Unit := unless is do throw .notMeant

/-- `if (!setjmp(…)) body`: a `longjmp` in it goes on behind it. -/
@[inline] def jumpsHere (body : M Unit) : M Unit := tryCatch body fun
  | .jump => pure ()
  | stop => throw stop

/-! ## Loops -/

/-- `for _ in loop do …` runs until something in it leaves. -/
structure Loop where

def loop : Loop := {}

/-- A loop that runs so many times at most. -/
@[specialize] def Loop.run {β : Type} (body : β → M (ForInStep β)) : (most : Nat) → β → M β
  | 0, _ => throw .endless
  | most + 1, b => do match ← body b with
    | .done b => pure b
    | .yield b => run body most b

instance : ForIn M Loop Unit where
  forIn _ b body := Loop.run (body ()) (2 ^ 32) b

end Codecs.C
