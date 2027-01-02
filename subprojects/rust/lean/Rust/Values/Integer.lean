import Rust.Values.Value

/-!
# What operators do with integers (expr.arith-logic, expr.operator.int-overflow)

"Integer operators will panic when they overflow when compiled in debug mode." (expr.operator.int-overflow.intro) In a constant that is an error (const-eval.const-expr.error).
-/

namespace Rust.Values

open Syntax Written

/-- "Type `usize` has the same number of bits as the platform's pointer type" (types-and-traits.fls_75lntwhg20l), which is 64 on this target. -/
def _root_.Rust.Syntax.IntKind.bits (kind : IntKind) : Nat := if kind.width == 0 then 64 else kind.width

/-- The smallest and the greatest value of a type, by the tables of the integer types (types-and-traits.fls_cokwseo3nnr, types-and-traits.fls_p2shoji3xg5a). -/
def least (kind : IntKind) : Int := if kind.isSigned then -((2 ^ (kind.bits - 1) : Nat) : Int) else 0
def greatest (kind : IntKind) : Int := ((2 ^ (if kind.isSigned then kind.bits - 1 else kind.bits) : Nat) : Int) - 1

/-- The rows of both tables: "`u8` | 0 | 2^8 - 1" (types-and-traits.fls_iikexw8ps6mk), "`u16` | 0 | 2^16 - 1" (types-and-traits.fls_cavasxxlgs7g), "`u32` | 0 | 2^32 - 1" (types-and-traits.fls_7sx92xsjx3pl),
"`u64` | 0 | 2^64 - 1" (types-and-traits.fls_q9f95uet7gq4), "`u128` | 0 | 2^128 - 1" (types-and-traits.fls_yjb3kzijd19v), "`i8` | - (2^7) | 2^7 - 1" (types-and-traits.fls_p9ffvtajr832), "`i16` | - (2^15) | 2^15 - 1"
(types-and-traits.fls_j6xan9f8udw7), "`i32` | - (2^31) | 2^31 - 1" (types-and-traits.fls_4t39p3ibkzu7), "`i64` | - (2^63) | 2^63 - 1" (types-and-traits.fls_egfoxke0lzje) and "`i128` | - (2^127) | 2^127 - 1"
(types-and-traits.fls_4c4qpel1tbqs). -/
theorem ranges :
    (∀ width ∈ [8, 16, 32, 64, 128], least ⟨width, false⟩ = 0 ∧ greatest ⟨width, false⟩ = 2 ^ width - 1) ∧
    (∀ width ∈ [8, 16, 32, 64, 128], least ⟨width, true⟩ = -(2 ^ (width - 1)) ∧ greatest ⟨width, true⟩ = 2 ^ (width - 1) - 1) := by
  decide

/-- The value of a type that has the bits of a number: "signed integers are always represented using two's complement" (expr.arith-logic.behavior/2, expr.negate.results/2). -/
def wrapped (kind : IntKind) (value : Int) : Int :=
  let value := value % ((2 ^ kind.bits : Nat) : Int)
  if value ≤ greatest kind then value else value - ((2 ^ kind.bits : Nat) : Int)

/-- "Integer operators will panic when they overflow when compiled in debug mode." (expr.operator.int-overflow.intro/1) "When `+`, `*` or binary `-` create a value greater than the maximum value, or less than the minimum value that can be stored" it's an overflow (expr.operator.int-overflow.binary-arith). -/
def fitting (kind : IntKind) (value : Int) : E Value := if least kind ≤ value && value ≤ greatest kind then return .int value else throw .panic

/-- The bits of a value as a number. -/
def bitsOf (kind : IntKind) (value : Int) : Nat := (value % ((2 ^ kind.bits : Nat) : Int)).toNat

/-- The operators of integers of one type, but for the shifts (expr.arith-logic.behavior/4). -/
def onIntegers (kind : IntKind) (op : BinaryOp) (a b : Int) : E Value :=
  match op with
  | .add => fitting kind (a + b)
  | .sub => fitting kind (a - b)
  | .mul => fitting kind (a * b)
  /- "For integer types, division by zero panics" (expr.arith-logic.behavior/9), and so does "`/` or `%`, where the left-hand argument is the smallest integer of a signed integer type and the right-hand argument is
  `-1`" (expr.operator.int-overflow.div). "Integer division rounds towards zero." (expr.arith-logic.behavior/5) -/
  | .div => if b == 0 then throw .panic else fitting kind (a.tdiv b)
  /- "Rust uses a remainder defined with truncating division" (expr.arith-logic.behavior/6): "the remainder will have the same sign as the dividend" (expr.arith-logic.behavior/7). -/
  | .rem => if b == 0 || (a == least kind && b == -1 && kind.isSigned) then throw .panic else return .int (a.tmod b)
  | .and => return .int (wrapped kind (bitsOf kind a &&& bitsOf kind b : Nat))
  | .or => return .int (wrapped kind (bitsOf kind a ||| bitsOf kind b : Nat))
  | .xor => return .int (wrapped kind (bitsOf kind a ^^^ bitsOf kind b : Nat))
  | .shl | .shr => throw .isOpen
  | .eq => return .bool (a == b)
  | .ne => return .bool (a != b)
  | .lt => return .bool (a < b)
  | .le => return .bool (a ≤ b)
  | .gt => return .bool (a > b)
  | .ge => return .bool (a ≥ b)

/-- "Using `<<` or `>>` where the right-hand argument is greater than or equal to the number of bits in the type of the left-hand argument, or is negative" is an overflow (expr.operator.int-overflow.shift). "Arithmetic
right shift on signed integer types, logical right shift on unsigned integer types." (expr.arith-logic.behavior/8) -/
def shifted (kind : IntKind) (isLeft : Bool) (a by' : Int) : E Value :=
  if by' < 0 || (kind.bits : Int) ≤ by' then throw .panic
  else if isLeft then return .int (wrapped kind (a * ((2 ^ by'.toNat : Nat) : Int)))
  else return .int (a.fdiv ((2 ^ by'.toNat : Nat) : Int))

/-- "Applying unary `-` to the most negative value of any signed integer type" is an overflow, "unless the operand is a literal expression" (expr.operator.int-overflow.unary-neg). -/
def negated (kind : IntKind) (isLiteral : Bool) (a : Int) : E Value := if isLiteral then return .int (wrapped kind (-a)) else fitting kind (-a)

/-- "Bitwise NOT" (expr.negate.results/4). -/
def inverted (kind : IntKind) (a : Int) : Value := .int (wrapped kind (-a - 1))

end Rust.Values
