import EcmaEngine.Binary64.Bits
import EcmaEngine.Binary64.Ops
import EcmaEngine.Binary64.Sqrt
import Node.Cpp.Memory

/-!
# The numbers of C++ on x86-64

`int` is `Int32`, `unsigned char` is `UInt8`, and so on; `double` is `EcmaEngine.Binary64`. What C++ gives no meaning, such as a sum of two `int` that
has no room in an `int`, stops.
-/

namespace Node.Cpp

open EcmaEngine (Binary64)

/-- `double` -/
def Double := Binary64

/-- `float`: the `double` with the same value. -/
structure Single where
  double : Double

instance : Inhabited Double := ⟨Binary64.zero false⟩
instance : Inhabited Single := ⟨⟨default⟩⟩

/-- `unsigned __int128` -/
abbrev UInt128 := BitVec 128

/-- A whole number of C++. -/
class Whole (α : Type) where
  bytes : Nat
  isSigned : Bool
  toInt : α → Int
  /-- The number that is the same modulo 2 to the number of bits: how C++ makes a number fit. -/
  ofInt : Int → α

export Whole (toInt ofInt)

instance : Whole UInt8 := ⟨1, false, (·.toNat), UInt8.ofInt⟩
instance : Whole UInt16 := ⟨2, false, (·.toNat), UInt16.ofInt⟩
instance : Whole UInt32 := ⟨4, false, (·.toNat), UInt32.ofInt⟩
instance : Whole UInt64 := ⟨8, false, (·.toNat), UInt64.ofInt⟩
instance : Whole UInt128 := ⟨16, false, (·.toNat), BitVec.ofInt 128⟩
instance : Whole Int8 := ⟨1, true, Int8.toInt, Int8.ofInt⟩
instance : Whole Int16 := ⟨2, true, Int16.toInt, Int16.ofInt⟩
instance : Whole Int32 := ⟨4, true, Int32.toInt, Int32.ofInt⟩
instance : Whole Int64 := ⟨8, true, Int64.toInt, Int64.ofInt⟩
/-- A `bool` becomes a number so; a number becomes a `bool` by `isTrue`. -/
instance : Whole Bool := ⟨1, false, fun b => if b then 1 else 0, (· != 0)⟩

variable [Surroundings]

section
variable {α β : Type} [Whole α] [Whole β]

/-- An integral conversion. -/
def cast (β : Type) [Whole β] (a : α) : β := ofInt (toInt a)

def isTrue (a : α) : Bool := toInt a != 0

def least (α : Type) [Whole α] : Int := if Whole.isSigned α then -(2 ^ (8 * Whole.bytes α - 1) : Nat) else 0
def most (α : Type) [Whole α] : Int := if Whole.isSigned α then (2 ^ (8 * Whole.bytes α - 1) : Nat) - 1 else (2 ^ (8 * Whole.bytes α) : Nat) - 1

/-- A number that must have room in its type. -/
def exact (n : Int) : M α := if least α ≤ n ∧ n ≤ most α then pure (ofInt n) else undefined "a number that has no room in its type"

/-- `a + b` of signed numbers, and the others. -/
def add (a b : α) : M α := exact (toInt a + toInt b)
def sub (a b : α) : M α := exact (toInt a - toInt b)
def mul (a b : α) : M α := exact (toInt a * toInt b)
def negate (a : α) : M α := exact (-toInt a)

/-- `a / b`, of any whole numbers. -/
def quotient (a b : α) : M α := if toInt b = 0 then undefined "a division by zero" else exact ((toInt a).tdiv (toInt b))
def remainder (a b : α) : M α :=
  if toInt b = 0 then undefined "a division by zero" else do let _ : α ← exact ((toInt a).tdiv (toInt b)); exact ((toInt a).tmod (toInt b))

/-- `a << n` and `a >> n` -/
def shiftLeft (a : α) (n : β) : M α :=
  if 0 ≤ toInt n ∧ toInt n < 8 * Whole.bytes α then pure (ofInt (toInt a * (2 ^ (toInt n).toNat : Nat))) else undefined "a shift by more bits than there are"
def shiftRight (a : α) (n : β) : M α :=
  if 0 ≤ toInt n ∧ toInt n < 8 * Whole.bytes α then pure (ofInt (toInt a / (2 ^ (toInt n).toNat : Nat))) else undefined "a shift by more bits than there are"

/-- The number that `n` bits have: what a bit field keeps. -/
def inBits (n : Nat) (a : α) : α :=
  let m := toInt a % (2 ^ n : Nat)
  if Whole.isSigned α ∧ m ≥ (2 ^ (n - 1) : Nat) then ofInt (m - (2 ^ n : Nat)) else ofInt m
end

/-! ## `float` and `double` -/

namespace Double
def ofWhole {α : Type} [Whole α] (a : α) : Double := Binary64.ofRat (toInt a : Int)
/-- A number as it is written, as a fraction. -/
def ofFraction (n : Int) (d : Nat) : Double := Binary64.ofRat (mkRat n d)
def add (a b : Double) : Double := Binary64.add a b
def sub (a b : Double) : Double := Binary64.add a (Binary64.neg b)
def mul (a b : Double) : Double := Binary64.mul a b
def div (a b : Double) : Double := Binary64.div a b
def neg (a : Double) : Double := Binary64.neg a
def isNaN : Double → Bool
  | .nan => true
  | _ => false
def isFinite : Double → Bool
  | .finite .. => true
  | _ => false
def lt (a b : Double) : Bool := Binary64.lt a b
def eq (a b : Double) : Bool := !a.isNaN && !b.isNaN && !Binary64.lt a b && !Binary64.lt b a
def le (a b : Double) : Bool := lt a b || eq a b
def isTrue (a : Double) : Bool := !eq a (.zero false)

/-- The value without what is behind the point. -/
def whole? : Double → Option Int
  | .finite neg m e _ => some (if neg then -((m * 2 ^ e / 2 ^ 1074 : Nat) : Int) else ((m * 2 ^ e / 2 ^ 1074 : Nat) : Int))
  | _ => none

/-- `static_cast<int>(x)` -/
def toWhole {α : Type} [Whole α] (x : Double) : M α := match x.whole? with
  | some n => exact n
  | none => undefined "a whole number from what is none"

/-- `static_cast<float>(x)`: the closest `float`, and of two that are as close the one whose last bit is 0. -/
def toSingle : Double → Single
  | .finite neg m e _ =>
    -- In units of 2^-1074, the unit of a small `float` is 2^925.
    let n := m * 2 ^ e
    let drop := max 925 (Nat.log2 n + 1 - 24)
    let q := n / 2 ^ drop
    let r := n % 2 ^ drop
    let q := if r > 2 ^ (drop - 1) ∨ r = 2 ^ (drop - 1) ∧ q % 2 = 1 then q + 1 else q
    let n := q * 2 ^ drop
    if n ≥ 2 ^ (1074 + 128) then ⟨if neg then Binary64.ofBits 0xFFF0000000000000 else Binary64.ofBits 0x7FF0000000000000⟩
    else ⟨Binary64.round neg n 1⟩
  | x => ⟨x⟩
end Double

namespace Single
def ofWhole {α : Type} [Whole α] (a : α) : Single := (Double.ofRound (toInt a)).toSingle
where
  /-- The number with its last bits as one, so that rounding twice gives what rounding once does. -/
  Double.ofRound (n : Int) : Double :=
    let a := n.natAbs
    let drop := Nat.log2 a + 1 - 50
    let q := a / 2 ^ drop
    let q := if a % 2 ^ drop ≠ 0 ∧ q % 2 = 0 then q + 1 else q
    Binary64.ofRat (((if n < 0 then -1 else 1) * (q * 2 ^ drop : Nat) : Int))
def ofFraction (n : Int) (d : Nat) : Single := (Double.ofFraction n d).toSingle
def add (a b : Single) : Single := (a.double.add b.double).toSingle
def sub (a b : Single) : Single := (a.double.sub b.double).toSingle
def mul (a b : Single) : Single := (a.double.mul b.double).toSingle
def div (a b : Single) : Single := (a.double.div b.double).toSingle
def neg (a : Single) : Single := ⟨a.double.neg⟩
def lt (a b : Single) : Bool := a.double.lt b.double
def eq (a b : Single) : Bool := a.double.eq b.double
def le (a b : Single) : Bool := a.double.le b.double
def isTrue (a : Single) : Bool := a.double.isTrue
def toWhole {α : Type} [Whole α] (x : Single) : M α := x.double.toWhole

def toBits (x : Single) : Nat := match x.double with
  | .nan => 0x7FC00000
  | .finite neg m e _ =>
    let s := if neg then 2 ^ 31 else 0
    let n := m * 2 ^ e / 2 ^ 925
    if n < 2 ^ 23 then s + n else
      let k := Nat.log2 n - 23
      s + (k + 1) * 2 ^ 23 + (n / 2 ^ k - 2 ^ 23)
  | x => if Binary64.lt x (.zero false) then 0xFF800000 else 0x7F800000

def ofBits (b : Nat) : Single :=
  let neg := b / 2 ^ 31 % 2 = 1
  let k := b / 2 ^ 23 % 256
  let f := b % 2 ^ 23
  if k = 255 then ⟨if f ≠ 0 then .nan else if neg then Binary64.ofBits 0xFFF0000000000000 else Binary64.ofBits 0x7FF0000000000000⟩
  else ⟨Binary64.round neg ((if k = 0 then f else (f + 2 ^ 23) * 2 ^ (k - 1)) * 2 ^ 925) 1⟩
end Single

/-- Where a `switch` goes on: at the piece of the first label that has the number. -/
def choose {α : Type} [BEq α] (v : α) : List (α × Nat) → (otherwise : Nat) → Nat
  | [], otherwise => otherwise
  | (a, k) :: rest, otherwise => if v == a then k else choose v rest otherwise

/-! ## Numbers and pointers in memory -/

/-- What can be read and written in one step. -/
class Scalar (α : Type) extends Inhabited α where
  size : Nat
  toBytes : α → List Byte
  /-- What the bytes of an object from a place on are. -/
  at_ : Array Byte → Nat → Except Stop α

@[instance_reducible] def ofWhole (α : Type) [Whole α] [Inhabited α] : Scalar α where
  size := Whole.bytes α
  toBytes a := digits (toInt a % (2 ^ (8 * Whole.bytes α) : Nat)).toNat (Whole.bytes α)
  at_ b k := (numberAt b k (Whole.bytes α)).map fun n => ofInt n

instance : Scalar UInt8 := ofWhole _
instance : Scalar UInt16 := ofWhole _
instance : Scalar UInt32 := ofWhole _
instance : Scalar UInt64 := ofWhole _
instance : Scalar UInt128 := ofWhole _
instance : Scalar Int8 := ofWhole _
instance : Scalar Int16 := ofWhole _
instance : Scalar Int32 := ofWhole _
instance : Scalar Int64 := ofWhole _
instance : Scalar Bool := ofWhole _
instance : Scalar Double := { size := 8, toBytes := fun x => digits (Binary64.toBits x) 8, at_ := fun b k => (numberAt b k 8).map Binary64.ofBits }
instance : Scalar Single := { size := 4, toBytes := fun x => digits x.toBits 4, at_ := fun b k => (numberAt b k 4).map .ofBits }
instance : Scalar Ptr := { size := 8, toBytes := bytesOf, at_ := pointerAt }

/-- Reads a number or a pointer. -/
def load (α : Type) [Scalar α] (p : Ptr) : M α := look p (some (Scalar.size α)) Scalar.at_

/-- Reads a pointer that somebody may not have written yet, to put it back. C++ gives the value of such eight bytes no meaning, and a compiled program keeps them as they are. -/
def loadKept (p : Ptr) : M Ptr := look p (some 8) fun b k => if (List.range 8).all fun i => b[k + i]? == some .blank then .ok .unwritten else pointerAt b k

/-- Writes a number or a pointer. -/
def store {α : Type} [Scalar α] (p : Ptr) (a : α) : M Unit := writeBytes p (Scalar.toBytes a)

/-- Reads a bit field: `width` bits from the bit `first` of the byte at `p` on. -/
def loadBits (α : Type) [Whole α] (first width : Nat) (p : Ptr) : M α := look p (some ((first + width + 7) / 8)) fun b k =>
  -- The bits first, then what they are in the type: for a `bool` every number but 0 is `true`.
  (numberAt b k ((first + width + 7) / 8)).map fun n => inBits width (ofInt (n / 2 ^ first % 2 ^ width : Nat))

/-- Writes a bit field. The bits beside it stay; where nobody has written them they are 0. -/
def storeBits {α : Type} [Whole α] (first width : Nat) (p : Ptr) (a : α) : M Unit := do
  let old := (← readBytes p ((first + width + 7) / 8)).foldr (fun b n => (match b with | .number x => x.toNat | _ => 0) + 256 * n) 0
  let value := (toInt a % (2 ^ width : Nat)).toNat
  let new := old % 2 ^ first + value * 2 ^ first + old / 2 ^ (first + width) * 2 ^ (first + width)
  writeBytes p (digits new ((first + width + 7) / 8))

/-- `reinterpret_cast<uintptr_t>(p)` -/
def numberOf (p : Ptr) : M UInt64 := match p with
  | .address n => pure (UInt64.ofNat n)
  | .unwritten => undefined "a read of what was never written"
  | p => if p.hasNumber then pure (UInt64.ofNat p.number) else missing "the number of such an address"

/-- `reinterpret_cast<T *>(n)` -/
def pointerOf (n : UInt64) : Ptr := .ofNumber n.toNat

end Node.Cpp
