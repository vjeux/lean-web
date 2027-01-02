import Rust.Types.Body

/-!
# Values, and the bytes that they are (memory, layout)

"The most basic unit of memory in Rust is a byte." (memory.bytes.intro) A value of a type has some of them, and reading bytes at a type can give no value at all: then the program has undefined behavior.
-/

namespace Rust.Values

open Names Written Syntax Types

/-- "Each byte may have one of the following values" (memory.bytes.contents): "An initialized byte containing a `u8` value and optional provenance" (memory.bytes.init), which nothing written here has yet, and
"An uninitialized byte." (memory.bytes.uninit/1) -/
inductive Byte where
  | init (value : UInt8)
  | uninit
  deriving DecidableEq, Repr, Inhabited

inductive Value where
  | bool (value : Bool)
  | int (value : Int)
  /-- A value that isn't written yet. What needs it stops. -/
  | isOpen
  | tuple (parts : List Value)
  | array (items : List Value)
  | data (fields : List (Nat × Value))
  /-- "Unions have no notion of an "active field". Instead, every union access just interprets the storage as the type of the field used for the access." (items.union.fields.intro) -/
  | union (bytes : List Byte)
  /-- What a `TokenStream` of the crate `proc_macro` has: "a token stream is roughly equivalent to `Vec<TokenTree>`" (macro.proc.proc_macro-crate.token-stream/3). Only the compiler makes one, and here the machine
  does what it does there. -/
  | tokens (trees : List Macro.TokenTree)
  deriving Inhabited

/-- Why there's no value. -/
inductive Stop where
  | panic
  | undefined (what : Undefined)
  /-- Something isn't written yet. -/
  | isOpen
  deriving Inhabited

abbrev E := Except Stop

/-- The size and the alignment of a type. -/
structure Layout where
  size : Nat
  align : Nat
  deriving DecidableEq, Repr, Inhabited

/-- "The size of most primitives is given in this table" (layout.primitive.size/1, layout.primitive.size/2): "An object with the boolean type has a size and alignment of 1 each." (type.bool.layout) "The unit tuple (`()`) … is guaranteed as a
zero-sized type to have a size of 0 and an alignment of 1." (layout.tuple.unit) "In most cases, their alignment is equal to their size" (layout.primitive.platform-specific-alignment), and on this target it's so for
each. -/
def primitiveLayout? : Typ → Option Layout
  | .bool => some ⟨1, 1⟩
  | .char => some ⟨4, 4⟩
  /- "`usize` and `isize` have a size big enough to contain every address on the target platform." (layout.primitive.size-minimum) -/
  | .int ⟨width, _⟩ => let bytes := (if width == 0 then 64 else width) / 8; some ⟨bytes, bytes⟩
  | .float width => some ⟨width / 8, width / 8⟩
  /- "The `!` type has a size of 0 and an alignment of 1." (type.never.layout) -/
  | .never | .tuple [] => some ⟨0, 1⟩
  | _ => none

/-- Whether a type is sized, where that is written: "Slices, trait objects, and str are examples of DSTs." (dynamic-sized.intro) -/
def isSized? : Typ → Option Bool
  | .slice _ | .str => some false
  | .param _ | .unknown | .var _ | .data .. => none
  | _ => some true

/-- The size and the alignment of a type: an array of `[T; N]` "has a size of `size_of::<T>() * N` and the same alignment of `T`" (layout.array), and "Pointers to sized types have the same size and alignment as `usize`"
(layout.pointer.thin). That of a struct or a union comes from `ofData`. -/
def layout? (ofData : ItemId → List Typ → Option Layout) : (most : Nat) → Typ → Option Layout
  | 0, _ => none
  | most + 1, own => match own with
    | .array of length => (layout? ofData most of).map fun one => ⟨one.size * length, one.align⟩
    | .reference _ to | .pointer _ to => if isSized? to == some true then some ⟨8, 8⟩ else none
    | .data item args => ofData item args
    | own => primitiveLayout? own

/-- The bytes of a number, the least significant one first, as the target has it. -/
def bytesOf : (count : Nat) → Nat → List Byte
  | 0, _ => []
  | count + 1, value => .init (UInt8.ofNat value) :: bytesOf count (value / 256)

def numberOf : List Byte → Option Nat
  | [] => some 0
  | .init value :: rest => (numberOf rest).map fun more => value.toNat + 256 * more
  | .uninit :: _ => none

/-- "The value false has the bit pattern `0x00` and the value true has the bit pattern `0x01`." (type.bool.repr) -/
def patternOfBool (value : Bool) : UInt8 := if value then 0x01 else 0x00

/-- The bytes of a value of a type. "The single byte of a `bool` is guaranteed to be initialized" (type.bool.validity). -/
def encode : Typ → Value → E (List Byte)
  | .bool, .bool value => return [.init (patternOfBool value)]
  | .int kind, .int value => match primitiveLayout? (.int kind) with
    | some own => return bytesOf own.size (value % (2 ^ (8 * own.size) : Nat)).toNat
    | none => throw .isOpen
  | .tuple [], .tuple [] => return []
  | _, _ => throw .isOpen

/-- The value that bytes are at a type. "It is undefined behavior for an object with the boolean type to have any other bit pattern" (type.bool.repr) than that of `false` and `true`. -/
def decode : Typ → List Byte → E Value
  | .bool, [.init value] =>
    if value == patternOfBool false then return .bool false else if value == patternOfBool true then return .bool true else throw (.undefined .invalidBool)
  | .bool, [.uninit] => throw (.undefined .invalidBool)
  | .int ⟨width, isSigned⟩, bytes => match numberOf bytes with
    | some value =>
      let width := if width == 0 then 64 else width
      return .int (if isSigned && 2 ^ (width - 1) ≤ value then (value : Int) - (2 ^ width : Nat) else value)
    /- "An integer … must be initialized, i.e., must not be obtained from uninitialized memory." (undefined.validity.scalar) -/
    | none => throw (.undefined .uninitialized)
  | .tuple [], [] => return .tuple []
  | _, _ => throw .isOpen

/-- What was stored of a `bool` is what is loaded (spec 073 FR20). -/
theorem decode_encode_bool (value : Bool) : (encode .bool (.bool value)).bind (decode .bool) = .ok (.bool value) := by
  cases value <;> rfl

/-! ## Operations on boolean values: each is its table -/

namespace OfBool

/-- The table of `!b` (type.bool.expr.not/1). -/
def not : Bool → Bool
  | true => false
  | false => true

/-- The table of `a | b` (type.bool.expr.or/1). -/
def or : Bool → Bool → Bool
  | true, true => true
  | true, false => true
  | false, true => true
  | false, false => false

/-- The table of `a & b` (type.bool.expr.and/1). -/
def and : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => false

/-- The table of `a ^ b` (type.bool.expr.xor/1). -/
def xor : Bool → Bool → Bool
  | true, true => false
  | true, false => true
  | false, true => true
  | false, false => false

/-- The table of `a == b` (type.bool.expr.cmp.eq/1). -/
def eq : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => true

/-- The table of `a > b` (type.bool.expr.cmp.greater/1). -/
def greater : Bool → Bool → Bool
  | true, true => false
  | true, false => true
  | false, true => false
  | false, false => false

/-- "`a != b` is the same as `!(a == b)`" (type.bool.expr.cmp.not-eq/1) -/
def notEq (a b : Bool) : Bool := not (eq a b)
/-- "`a >= b` is the same as `a == b | a > b`" (type.bool.expr.cmp.greater-eq/1) -/
def greaterEq (a b : Bool) : Bool := or (eq a b) (greater a b)
/-- "`a < b` is the same as `!(a >= b)`" (type.bool.expr.cmp.less/1) -/
def less (a b : Bool) : Bool := not (greaterEq a b)
/-- "`a <= b` is the same as `a == b | a < b`" (type.bool.expr.cmp.less-eq/1) -/
def lessEq (a b : Bool) : Bool := or (eq a b) (less a b)

/-- "When using certain operator expressions with a boolean type for its operands, they evaluate using the rules of boolean logic." (type.bool.expr.intro) These have two operands and a table. -/
def binary? : BinaryOp → Option (Bool → Bool → Bool)
  | .or => some or
  | .and => some and
  | .xor => some xor
  | .eq => some eq
  | .gt => some greater
  | .ne => some notEq
  | .ge => some greaterEq
  | .lt => some less
  | .le => some lessEq
  | _ => none

end OfBool
end Rust.Values
