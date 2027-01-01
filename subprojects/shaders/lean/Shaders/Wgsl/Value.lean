import Raster.Real.Format
import Shaders.Wgsl.Type

/-!
# Values

A value of WGSL. The text often allows several results, so a scalar here is the one that is taken, with bounds of all that are allowed in its
place. Everything that is decided goes by the one that is taken; what has bounds that are apart says that it could have been decided otherwise.
-/

namespace Shaders.Wgsl

open Raster.Real

/-- A number of a floating point type, or what is not one (§15.7.1). Zero has no sign here: §15.7.2, “Implementations may ignore the sign field
of a floating point zero value. That is, a zero with a positive sign may behave like a zero a with a negative sign, and vice versa.” -/
inductive Extended where
  | finite (x : Dyadic)
  | infinity (isNegative : Bool)
  /-- A NaN, with its bits in its type if it is made of bits: a reinterpretation gives them back (§17.2). -/
  | nan (bits : Option Nat)
deriving DecidableEq, Repr, Inhabited

/-- What the operators of an expression made a number of, for the other results that another order of them has (`Shaders.Wgsl.Reorder`). -/
structure Operations where
  /-- Whether they are additions and subtractions, or multiplications and divisions. -/
  isSum : Bool
  /-- Bounds of the exact result. -/
  exact : Interval
  /-- The same operations with the magnitudes of the numbers, and with additions for subtractions. -/
  size : Dyadic
  /-- No result on the way is further from 0 than this, whatever the order is, and none but 0 is closer to it than that. -/
  most : Dyadic
  least : Dyadic
  /-- How many roundings a number goes through at most. -/
  roundings : Nat
  /-- If all the numbers are known: the exponent of a power of two that the result is a multiple of, and the least such exponent on the way. -/
  unit : Option (Int × Int)
  /-- The numbers, if they are few and there is no division. -/
  numbers : Option (List Interval)
deriving DecidableEq, Repr, Inhabited

/-- A scalar. Its type is known where it is used. -/
inductive Approx where
  /-- A truth value; if it is not sure, the other one is allowed too. -/
  | bool (value isSure : Bool)
  /-- An integer, between two others. -/
  | int (value low high : Int)
  /-- A floating point number, with bounds that are finite numbers of its type. Without bounds it can be any value of the type: §8.2, “the result
  of that evaluation is an indeterminate value of the expression’s static type, meaning some arbitrary implementation-chosen value of the
  static type.” What made it is only known inside of its expression. -/
  | float (value : Extended) (range : Option Interval) (madeBy : Option Operations)
deriving DecidableEq, Repr, Inhabited

/-- A value. -/
inductive Value where
  | scalar (type : Scalar) (is : Approx)
  | vec (type : Scalar) (components : List Approx)
  /-- A matrix, by its columns. -/
  | mat (type : Scalar) (columns : List (List Approx))
  | array (elements : List Value)
  /-- A structure, by the names of its members. -/
  | struct (members : List (String × Value))
deriving Repr, Inhabited

/-- Why an expression has no value although its type is right. If it is a const-expression that is a shader-creation error, and if it is an
override-expression a pipeline-creation error (§2.2). -/
inductive Fault where
  /-- §6.2.1: “An evaluation of an expression in one of these types must not overflow or produce an infinite or NaN value.” -/
  | abstractOverflow
  /-- §15.7.2: “A shader-creation error results if any const-expression of floating-point type overflows or evaluates to NaN or infinity. A
  pipeline-creation error results if any override-expression of floating-point type overflows or evaluates to NaN or infinity.” -/
  | floatOverflow
  /-- The same inside of the expression that a function is as accurate as, where the result itself may be a number. §15.7.4: “A WebGPU implementation may implement the operation differently, with better
  accuracy or with greater tolerance for extreme inputs.” So another implementation can take it. -/
  | formulaOverflow
  /-- §8.8, of `/` and `%`: “If e2 is zero: It is a shader-creation error if e2 is a const-expression. It is a pipeline-creation error if e2 is an
  override-expression.” -/
  | divisionByZero
  /-- §8.8: “If e1 is most negative value in T, and e2 is -1: It is a shader-creation error if e1 and e2 are const-expressions. It is a
  pipeline-creation error if e1 and e2 are override-expressions.” -/
  | quotientOverflow
  /-- §8.10: “If e2 is greater than or equal to the bit width of e1, then: It is a shader-creation error if e2 is a const-expression. It is a
  pipeline-creation error if e2 is an override-expression.” -/
  | shiftTooFar
  /-- §8.10: “When both e1 and e2 are known before shader execution start, the result must not overflow”. -/
  | shiftOverflow
  /-- §17.1.2.16, and in the same way of other types: “If T is AbstractInt, this is an identity operation if the e can be represented in u32,
  otherwise it produces a shader-creation error.” -/
  | notRepresentable
  /-- An index that is not one of a component, a column or an element (§8.5). -/
  | outOfBounds
  /-- What a built-in function asks of its arguments (§17), by the name of the function. -/
  | argumentsOf (function : String)
  /-- What nobody has written yet. -/
  | unsupported (what : String)
deriving DecidableEq, Repr

/-- A fault in words, for a run that has stopped at one. -/
def Fault.said : Fault → String
  | .abstractOverflow => "an abstract number that overflows"
  | .floatOverflow => "a floating point number that overflows"
  | .formulaOverflow => "a formula that overflows"
  | .divisionByZero => "a division by zero"
  | .quotientOverflow => "a quotient that overflows"
  | .shiftTooFar => "a shift by too many bits"
  | .shiftOverflow => "a shift that overflows"
  | .notRepresentable => "a number that its type does not have"
  | .outOfBounds => "an index out of bounds"
  | .argumentsOf function => "the arguments of " ++ function
  | .unsupported what => what

/-- A fault that came up inside of the expression that a function is as accurate as. -/
def Fault.inside : Fault → Fault
  | .floatOverflow => .formulaOverflow
  | f => f

/-- What is wrong, or a value. -/
abbrev Evaluated (α : Type) := Except Fault α

/-! ## The scalar types -/

/-- The format of a floating point type (§6.2.4): “The f32 type is the set of 32-bit floating point values of the IEEE-754 binary32 (single
precision) format.” “The f16 type is the set of 16-bit floating point values of the IEEE-754 binary16 (half precision) format.” “The
AbstractFloat type is the set of finite floating point numbers representable in the IEEE-754 binary64 (double precision) format.” -/
def Scalar.format? : Scalar → Option Format
  | .f32 => some binary32
  | .f16 => some binary16
  | .abstractFloat => some binary64
  | _ => none

/-- How many bits an integer type has: “The AbstractInt type is the set of integers representable in the 64-bit two’s complement format”, “The u32
type is the set of 32-bit unsigned integers”, “The i32 type is the set of 32-bit signed integers.” -/
def Scalar.bits : Scalar → Nat
  | .abstractInt => 64
  | _ => 32

/-- The least and the greatest value of an integer type (§6.2.1, §6.2.3). -/
def Scalar.range : Scalar → Int × Int
  | .u32 => (0, 2 ^ 32 - 1)
  | s => (-2 ^ (s.bits - 1), 2 ^ (s.bits - 1) - 1)

def Scalar.isInteger : Scalar → Bool
  | .abstractInt | .i32 | .u32 => true
  | _ => false

/-! ## Scalars -/

namespace Approx

def ofBool (b : Bool) : Approx := .bool b true
def ofInt (n : Int) : Approx := .int n n n
def ofFloat (x : Dyadic) : Approx := .float (.finite x) (some (.point x)) none

/-- Any value of a type, where the zero value is the one that is taken. -/
def any : Scalar → Approx
  | .bool => .bool false false
  | .f32 | .f16 | .abstractFloat => .float (.finite 0) none none
  | s => .int 0 s.range.1 s.range.2

/-- The zero value of a type (§17.1.1). -/
def zero : Scalar → Approx
  | .bool => .ofBool false
  | .f32 | .f16 | .abstractFloat => .ofFloat 0
  | _ => .ofInt 0

/-- Whether no other value is allowed. -/
def isSure : Approx → Bool
  | .bool _ isSure => isSure
  | .int _ low high => low = high
  | .float _ range _ => range.any (·.isPoint)

def toInt? : Approx → Option Int
  | .int n _ _ => some n
  | _ => none

def toBool? : Approx → Option Bool
  | .bool b _ => some b
  | _ => none

end Approx

/-! ## Integers -/

/-- §6.2.3: “Expressions on concrete integer types that overflow produce a result that is modulo 2^bitwidth”. -/
def wrap (s : Scalar) (n : Int) : Int :=
  let m := n % 2 ^ s.bits
  if s = .u32 then m else if m ≥ 2 ^ (s.bits - 1) then m - 2 ^ s.bits else m

/-- The bits of an integer: “It uses the two’s complement representation, with the sign bit in the most significant bit position.” -/
def toBits (s : Scalar) (n : Int) : Nat := (n % 2 ^ s.bits).toNat

/-- The integer of a type that some bits stand for. -/
def ofBits (s : Scalar) (n : Nat) : Int := wrap s n

/-- An exact result as a value of an integer type. -/
def ofExact (s : Scalar) (n : Int) : Evaluated Int :=
  if s.range.1 ≤ n ∧ n ≤ s.range.2 then .ok n
  else if s = .abstractInt then .error .abstractOverflow
  else .ok (wrap s n)

/-- The operators of integers (§8.8, §8.10). What a module may not do with operands that are known before a shader runs is `refuse`'s matter. -/
def integerOperator (s : Scalar) (operator : String) (a b : Int) : Evaluated Int :=
  match operator with
  | "+" => ofExact s (a + b)
  | "-" => ofExact s (a - b)
  | "*" => ofExact s (a * b)
  -- “If e2 is zero: […] Otherwise, e1.” “If e1 is most negative value in T, and e2 is -1: […] Otherwise, e1.” “truncate(x) otherwise, where x is
  -- the real-valued quotient e1 ÷ e2.” “Otherwise, the integer q such that e1 = q × e2 + r, where 0 ≤ r < e2.”
  | "/" => if b = 0 then .ok a else ofExact s (a.tdiv b)
  -- “if e2 is zero: […] Otherwise, 0.” “If e1 is the most negative value in T, and e2 is -1: […] Otherwise, 0.” “Otherwise, e1 - truncate(e1 ÷ e2) ×
  -- e2 where the quotient is computed as a real value.” “Otherwise, the integer r such that e1 = q × e2 + r, where q is an integer and 0 ≤ r < e2.”
  | "%" => if b = 0 then .ok 0 else .ok (a.tmod b)
  | "&" => .ok (ofBits s (toBits s a &&& toBits s b))
  | "|" => .ok (ofBits s (toBits s a ||| toBits s b))
  | "^" => .ok (ofBits s (toBits s a ^^^ toBits s b))
  -- “Shift e1 left, inserting zero bits at the least significant positions, and discarding the most significant bits. The number of bits to shift is
  -- the value of e2, modulo the bit width of e1.” Of an abstract one: “The e2+1 most significant bits of e1 must have the same bit value.
  -- Otherwise overflow would occur.”
  | "<<" =>
    if s = .abstractInt then
      if a = 0 then .ok 0 else if b ≥ 64 then .error .abstractOverflow else ofExact s (a * 2 ^ b.toNat)
    else .ok (wrap s (a * 2 ^ (b.toNat % s.bits)))
  -- “Shift e1 right, discarding the least significant bits.” “If e1 is negative, each inserted bit is 1, and so the result is also negative.”
  | ">>" => .ok (a >>> if s = .abstractInt then b.toNat else b.toNat % s.bits)
  | _ => .error (.unsupported s!"the operator {operator}")

/-- The bounds of what an operator makes of all integers between bounds: `+`, `-` and `*` have their least and greatest results at the ends, if
none of them is outside the type. Of the others any result is said to be allowed. -/
def integerRange (s : Scalar) (operator : String) (a b c d : Int) : Int × Int :=
  let ends (f : Int → Int → Int) : Int × Int :=
    let all := [f a c, f a d, f b c, f b d]
    let low := all.foldl min (f a c)
    let high := all.foldl max (f a c)
    if s.range.1 ≤ low ∧ high ≤ s.range.2 then (low, high) else s.range
  match operator with
  | "+" => ends (· + ·)
  | "-" => ends (· - ·)
  | "*" => ends (· * ·)
  | _ => s.range

/-! ## Comparisons (§8.9) -/

/-- Whether a comparison is true, by the order of two numbers; of a NaN there is none. §15.7.1: “A NaN is never equal to, less than, or greater than
any other floating point value. Such comparisons yield false.” -/
def compareBy (operator : String) (order : Option Ordering) : Bool := match operator, order with
  | "==", some o => o = .eq
  | "!=", o => o ≠ some .eq
  | "<", some o => o = .lt
  | "<=", some o => o ≠ .gt
  | ">", some o => o = .gt
  | ">=", some o => o ≠ .lt
  | _, _ => false

/-- Whether a comparison is the same for all numbers between two bounds and two others. -/
def isDecided {α : Type} [LT α] [DecidableLT α] [DecidableEq α] (operator : String) (a b c d : α) : Bool :=
  let isLess : Bool := b < c
  let isGreater : Bool := d < a
  let isEqual : Bool := a = b && c = d && a = c
  match operator with
  | "==" | "!=" => isLess || isGreater || isEqual
  -- Never less: the least left one is not less than the greatest right one.
  | "<" | ">=" => isLess || !(a < d)
  | ">" | "<=" => isGreater || !(c < b)
  | _ => false

def Extended.compare : Extended → Extended → Option Ordering
  | .nan _, _ | _, .nan _ => none
  | .finite x, .finite y => some (if x < y then .lt else if x = y then .eq else .gt)
  | .infinity a, .infinity b => some (if a = b then .eq else if a then .lt else .gt)
  | .infinity a, .finite _ => some (if a then .lt else .gt)
  | .finite _, .infinity b => some (if b then .gt else .lt)

/-! ## Truth values (§8.7, §8.9) -/

/-- “Logical "or". Component-wise when T is a vector. Evaluates both e1 and e2.” “Logical "and". Component-wise when T is a vector. Evaluates both e1
and e2.” The other operand of a truth value that is sure can make the result sure. -/
def boolOperator (operator : String) (a isSure b isSure' : Bool) : Approx := match operator with
  | "&" | "&&" => .bool (a && b) (isSure && isSure' || isSure && !a || isSure' && !b)
  | "|" | "||" => .bool (a || b) (isSure && isSure' || isSure && a || isSure' && b)
  | "!=" => .bool (a != b) (isSure && isSure')
  | _ => .bool (a == b) (isSure && isSure')

end Shaders.Wgsl
